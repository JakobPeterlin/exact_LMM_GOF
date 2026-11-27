#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -x .tools/elan/bin/lake ]; then
  export ELAN_HOME="$PWD/.tools/elan"
  export PATH="$ELAN_HOME/bin:$PATH"
fi
lake build
python3 audit.py
lake env lean EnvironmentAudit.lean
