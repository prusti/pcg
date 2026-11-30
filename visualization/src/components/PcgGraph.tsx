import React, { useEffect, useState, useRef, useCallback } from "react";
import { loadPcgGraph, PcgRenderer } from "../load_pcg_graph";
import panzoom, { PanZoom } from "panzoom";
import { CurrentPoint, FunctionSlug } from "../types";
import { Api } from "../api";
import {
  PcgBlockVisualizationData,
  ValidityConditionsDebugRepr,
} from "../generated_types";
import { assert } from "../util";

interface PcgGraphProps {
  renderer: PcgRenderer;
  showPCG: boolean;
  navigatorReservedWidth: string;
  currentPoint: CurrentPoint;
  selectedFunction: FunctionSlug;
  api: Api;
  pcgData: PcgBlockVisualizationData;
  onHighlightMirEdges: (edges: Set<string>) => void;
}

function getPcgDotGraphFilename(
  currentPoint: CurrentPoint,
  selectedFunction: string,
  graphs: PcgBlockVisualizationData
): string | null {
  assert(!!graphs, "graphs is falsy");
  if (
    currentPoint.type !== "stmt" ||
    graphs.statements.length <= currentPoint.stmt
  ) {
    return null;
  }
  if (currentPoint.navigatorPoint.type === "action") {
    if (currentPoint.navigatorPoint.phase === "successor") {
      return null;
    }
    const filename =
      graphs.statements[currentPoint.stmt].graphs.actions[
        currentPoint.navigatorPoint.phase
      ][currentPoint.navigatorPoint.index];
    return `data/${selectedFunction}/${filename}`;
  }

  const navPoint = currentPoint.navigatorPoint;
  if (navPoint.type !== "iteration") {
    return null;
  }

  const phases = graphs.statements[currentPoint.stmt].graphs.at_phase;
  const phaseIndex = phases.findIndex((p) => p.phase === navPoint.name);

  if (phaseIndex === -1 || phases.length === 0) {
    return null;
  }

  const filename: string = phases[phaseIndex].filename;
  return `data/${selectedFunction}/${filename}`;
}

interface ElementWithPaths extends globalThis.Element {
  _highlightedPaths?: Array<{
    path: globalThis.SVGPathElement;
    originalStroke: string;
    originalWidth: string;
  }>;
}

const PcgGraph: React.FC<PcgGraphProps> = ({
  renderer,
  showPCG,
  navigatorReservedWidth,
  currentPoint,
  selectedFunction,
  api,
  onHighlightMirEdges,
  pcgData,
}) => {
  const [svgContent, setSvgContentInternal] = useState<string>("");
  const [loadedRenderer, setLoadedRenderer] = useState<PcgRenderer | null>(null);
  const [error, setError] = useState<string | null>(null);
  const setSvgContent = useCallback(
    (newSvgContent: string) => {
      console.log("Updated SVG content");
      setSvgContentInternal(newSvgContent);
    },
    [setSvgContentInternal]
  );
  const [edgeMetadata, setEdgeMetadata] = useState<Record<
    string,
    ValidityConditionsDebugRepr
  > | null>(null);
  const containerRef = useRef<HTMLDivElement>(null);
  const panzoomInstanceRef = useRef<PanZoom | null>(null);
  const currentlyHighlightedRef = useRef<{
    path: globalThis.SVGPathElement;
    originalStroke: string;
    originalWidth: string;
  } | null>(null);

  useEffect(() => {
    let cancelled = false;
    const loadGraph = async () => {
      setError(null);
      setLoadedRenderer(null);
      const dotFilePath = getPcgDotGraphFilename(
        currentPoint,
        selectedFunction,
        pcgData
      );

      if (!dotFilePath) {
        setSvgContent("");
        setEdgeMetadata(null);
        return;
      }

      const { svg, metadataPath, renderer: actualRenderer } = await loadPcgGraph(api, dotFilePath, renderer);
      if (cancelled) return;
      setLoadedRenderer(actualRenderer);

      svg.setAttribute("width", "100%");
      svg.setAttribute("height", "100%");

      setEdgeMetadata(null);
      setSvgContent(svg.outerHTML);

      // Try to load corresponding JSON file
      try {
        const jsonData = await api.fetchDotFile(metadataPath);
        if (cancelled) return;
        setEdgeMetadata(
          JSON.parse(jsonData) as Record<string, ValidityConditionsDebugRepr>
        );
      } catch {
        // JSON file doesn't exist, that's fine
        if (!cancelled) setEdgeMetadata(null);
      }
    };

    loadGraph().catch((error: unknown) => {
      if (cancelled) return;
      setSvgContent("");
      setEdgeMetadata(null);
      setError(error instanceof Error ? error.message : String(error));
    });
    return () => { cancelled = true; };
  }, [api, currentPoint, selectedFunction, setSvgContent, pcgData, renderer]);

  useEffect(() => {
    if (!containerRef.current || !svgContent) return;

    const svgElement = containerRef.current.querySelector("svg");
    if (!svgElement) return;

    if (panzoomInstanceRef.current) {
      panzoomInstanceRef.current.dispose();
    }

    panzoomInstanceRef.current = panzoom(svgElement, {
      maxZoom: 10,
      minZoom: 0.1,
      bounds: true,
      boundsPadding: 0.1,
    });

    // Store event listeners for cleanup
    const eventListeners: Array<{
      element: globalThis.Element;
      type: string;
      listener: globalThis.EventListener;
    }> = [];

    // Add hover listeners for edges if we have metadata
    if (edgeMetadata) {
      const gElements = svgElement.querySelectorAll("g[id]");

      gElements.forEach((gElement) => {
        const id = gElement.getAttribute("data-edge-id") || gElement.getAttribute("id");
        if (id && edgeMetadata[id]) {
          // Make the element look hoverable
          (gElement as globalThis.HTMLElement).style.cursor = "pointer";

          const mouseenterHandler = () => {
            // Clear any previously highlighted edge
            if (currentlyHighlightedRef.current) {
              const prev = currentlyHighlightedRef.current;
              prev.path.setAttribute("stroke", prev.originalStroke);
              prev.path.setAttribute("stroke-width", prev.originalWidth);
            }

            // Graphviz creates multiple path elements - highlight all paths that are part of the edge
            const edgeGroup = svgElement.getElementById(id) || gElement;
            const allPaths = Array.from(edgeGroup.querySelectorAll("path"));
            let pathsToHighlight = allPaths.filter((p) => {
              // Skip filled paths (arrowheads) - only highlight stroked paths
              const fill = p.getAttribute("fill");
              const stroke = p.getAttribute("stroke");
              return fill === "none" || (!fill && stroke);
            });

            if (pathsToHighlight.length === 0 && allPaths.length > 0) {
              // If no paths match our filter, just use all paths
              pathsToHighlight = allPaths;
            }

            // Store original values and highlight
            const highlightedPaths: Array<{
              path: globalThis.SVGPathElement;
              originalStroke: string;
              originalWidth: string;
            }> = [];
            pathsToHighlight.forEach((p) => {
              const currentStroke = p.getAttribute("stroke") || "black";
              const currentWidth = p.getAttribute("stroke-width") || "1";
              highlightedPaths.push({
                path: p as globalThis.SVGPathElement,
                originalStroke: currentStroke,
                originalWidth: currentWidth,
              });
              p.setAttribute("stroke", "#ff6b00");
              p.setAttribute("stroke-width", "3");
            });

            if (highlightedPaths.length > 0) {
              // Store first path for reference (we'll restore all in mouseleave)
              currentlyHighlightedRef.current = highlightedPaths[0];
              // Store all paths for restoration
              (gElement as ElementWithPaths)._highlightedPaths =
                highlightedPaths;
            }

            // Extract MIR edges from branch choices
            const mirEdges = new Set<string>();
            const metadata = edgeMetadata[id];
            metadata.branch_choices.forEach((branchChoice) => {
              if (branchChoice.from && branchChoice.chosen) {
                const from = branchChoice.from.replace("bb", "");
                branchChoice.chosen.forEach((to: string) => {
                  const toNum = to.replace("bb", "");
                  const edgeKey = `${from}-${toNum}`;
                  mirEdges.add(edgeKey);
                });
              }
            });

            onHighlightMirEdges(mirEdges);
          };

          const mouseleaveHandler = () => {
            // Restore all highlighted paths
            const highlightedPaths = (gElement as ElementWithPaths)
              ._highlightedPaths;
            if (highlightedPaths) {
              highlightedPaths.forEach(
                ({ path, originalStroke, originalWidth }) => {
                  path.setAttribute("stroke", originalStroke);
                  path.setAttribute("stroke-width", originalWidth);
                }
              );
              delete (gElement as ElementWithPaths)._highlightedPaths;
            }

            if (currentlyHighlightedRef.current) {
              currentlyHighlightedRef.current = null;
            }

            // Clear MIR edge highlighting
            onHighlightMirEdges(new Set());
          };

          gElement.addEventListener("mouseenter", mouseenterHandler);
          gElement.addEventListener("mouseleave", mouseleaveHandler);

          eventListeners.push(
            {
              element: gElement,
              type: "mouseenter",
              listener: mouseenterHandler,
            },
            {
              element: gElement,
              type: "mouseleave",
              listener: mouseleaveHandler,
            }
          );
        }
      });
    }

    return () => {
      // Clean up event listeners
      eventListeners.forEach(({ element, type, listener }) => {
        element.removeEventListener(type, listener);

        // Restore any highlighted paths on this element
        const highlightedPaths = (element as ElementWithPaths)
          ._highlightedPaths;
        if (highlightedPaths) {
          highlightedPaths.forEach(
            ({ path, originalStroke, originalWidth }) => {
              path.setAttribute("stroke", originalStroke);
              path.setAttribute("stroke-width", originalWidth);
            }
          );
          delete (element as ElementWithPaths)._highlightedPaths;
        }
      });

      // Clear any highlighted edges
      if (currentlyHighlightedRef.current) {
        currentlyHighlightedRef.current = null;
      }

      // Clear MIR highlighting
      onHighlightMirEdges(new Set());

      if (panzoomInstanceRef.current) {
        panzoomInstanceRef.current.dispose();
        panzoomInstanceRef.current = null;
      }
    };
  }, [svgContent, edgeMetadata, onHighlightMirEdges]);

  return (
    <div
      id="pcg-graph"
      style={{
        flex: 1,
        minWidth: 0,
        display: showPCG ? "flex" : "none",
        flexDirection: "column",
        overflow: "hidden",
        marginRight: navigatorReservedWidth,
      }}
    >
      {renderer === "svg" && loadedRenderer === "dot" && (
        <div role="status" style={{ padding: "8px" }}>
          Custom Hypergraph SVG is unavailable for this snapshot. Showing Graphviz.
        </div>
      )}
      {error && <div role="alert" style={{ padding: "8px" }}>{error}</div>}
      <div
        ref={containerRef}
        style={{ flex: 1, minHeight: 0, overflow: "hidden" }}
        dangerouslySetInnerHTML={{ __html: svgContent }}
      />
    </div>
  );
};

export default PcgGraph;
