#!/bin/sh
# Regenerate tests/cases/*.expected using Node.js as the reference engine.
cd "$(dirname "$0")"
for f in cases/*.js; do
  node -r ./prelude.node.js "$f" > "${f%.js}.expected" 2>/dev/null
done
