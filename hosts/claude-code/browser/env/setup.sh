#!/bin/sh
# Installs the pinned Playwright MCP server of the example of a browser outside the
# repository, into the folder TRIEL_BROWSER_PREFIX (default $HOME/.triel-browser):
# PREFIX/node_modules, from package.json and package-lock.json (npm ci, no install
# scripts: the server uses a browser that is already installed, it downloads none).
# It may run again. The Python packages of requirements.txt are installed with
# pip install -r requirements.txt.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
PREFIX=${TRIEL_BROWSER_PREFIX:-$HOME/.triel-browser}
mkdir -p "$PREFIX"
cp "$HERE/package.json" "$HERE/package-lock.json" "$PREFIX/"
cd "$PREFIX"
npm ci --no-audit --no-fund --ignore-scripts --loglevel=error
node -e "const p=require('$PREFIX/node_modules/@playwright/mcp/package.json'); console.log('installed ' + p.name + ' ' + p.version + ' in $PREFIX')"
