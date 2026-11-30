# PCG Viewer Server

A web server for visualizing PCG outputs. This server allows users to upload Rust files and view their PCG visualizations through a web interface.

## Prerequisites

- NPM, Rust and Cargo installed

## Setup

Run the following commands to build the project:

```bash
npm install
cargo build
```

## Running the Server

1. Start the server:

```bash
cargo run
```

2. Open your web browser and navigate to `http://localhost:4000`
3. Upload a Rust file through the web interface
4. After successful processing, you'll be automatically redirected to view the PCG visualization

The visualization remains available at its unique URL until the server is restarted

The upload form defaults to **Graphviz**, which generates DOT graphs only.
Select **Custom Hypergraph SVG** to generate both SVG and DOT graphs. Set
`PCG_LEGACY_GRAPH_RENDERER=false` when starting the server to change the form's
default to **Custom Hypergraph SVG**. An explicit form selection overrides the
server default.

The viewer opens with the renderer selected during upload. Trace URLs without a
`renderer` parameter open with **Graphviz**. Use **Settings → PCG renderer** to
switch between renderers. If **Custom Hypergraph SVG** is selected for a snapshot
without SVG, the viewer shows Graphviz and displays a status message.
