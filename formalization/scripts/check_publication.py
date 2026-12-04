#!/usr/bin/env python3
"""Check publication invariants independently of generated build outputs."""
from io import BytesIO
from pathlib import Path
import hashlib,json
import subprocess
import tarfile

root=Path(__file__).resolve().parents[1]
repo=root.parent
baseline_source=(root/'verification/publication-baseline.json').read_bytes()
assert hashlib.sha256(baseline_source).hexdigest()=='90f594f7d38e9a293bf2627754afd5e72a65065a8a052bbbc510149a87f53a78'
baseline=json.loads(baseline_source)
historical_commit='ea43fcc3fc033d7c6ce0887d5747c05868879508'
assert baseline['previous_main']==historical_commit
assert json.loads((root/'SOURCE.json').read_text())['commit']==historical_commit
manifest=(root/'verification/proof-source-sha256.txt').read_bytes()
assert hashlib.sha256(manifest).hexdigest()==baseline['frozen_proof_manifest_sha256']
rows=[line.split('  ',1) for line in manifest.decode().splitlines()]
assert len(rows)==baseline['frozen_proof_file_count']==99
for expected,rel in rows:
 assert hashlib.sha256((root/rel).read_bytes()).hexdigest()==expected,rel
actual={p.relative_to(root).as_posix() for p in (root/'Krylov').glob('*.lean')}|{'Krylov.lean','Audit.lean','SemanticDependencies.lean'}
assert actual=={rel for _,rel in rows}
assert root.name=='formalization'

# Read the original recorded bytes independently of the live checkout.
historical_tree=subprocess.check_output(['git','archive',historical_commit],cwd=repo)
with tarfile.open(fileobj=BytesIO(historical_tree)) as archive:
 for rel,expected in baseline['unchanged_existing_files'].items():
  assert hashlib.sha256(archive.extractfile(rel).read()).hexdigest()==expected,rel

# These live paths are inventoried by PUBLIC_TREE.sha256 and checked by
# verify_assets.py. Their historical counterparts remain checked above.
live_paths={
 'CLAIMS.md', 'REPRODUCIBILITY.md', 'paper/CLAIM_SOURCE_MAP.md', 'paper/main.bbl',
 'paper/main.pdf', 'paper/main.tex', 'paper/references.bib', 'scripts/check_paper.py',
 'scripts/staging_common.py', 'scripts/verify_assets.py',
}
record_source=(repo/'provenance/BIBLIOGRAPHY_ORCID_2026-10-04.json').read_bytes()
assert hashlib.sha256(record_source).hexdigest()=='a7370a5d7e48f7ac220c82c945e651ecdbea3cbb9304c31879cdbf1be305ecbe'
record=json.loads(record_source)
frozen_files_checked=0
for rel,expected in baseline['unchanged_existing_files'].items():
 if rel in live_paths or (rel.startswith('paper/sections/') and rel.endswith('.tex')):
  continue
 actual_hash=hashlib.sha256((repo/rel).read_bytes()).hexdigest()
 if actual_hash!=expected:
  # The dated author-metadata maintenance is already part of the archived copy.
  assert rel in {'docs/conjecture1_counterexamples.tex',
                 'docs/CONJECTURE1_COUNTEREXAMPLES.md','release_assets/manuscript.pdf',
                 'release_assets/paper-source.zip','release_assets/Conjecture1_exact_counterexamples.pdf',
                 'release_assets/README.md','release_assets/RELEASE_ASSETS.sha256'},rel
  row=record['publication_metadata_hash_updates'].get(rel,{})
  assert row.get('before')==expected and row.get('after')==actual_hash,rel
 frozen_files_checked+=1
workflow=(repo/'.github/workflows/lean-verification.yml').read_text()
assert 'working-directory: formalization' in workflow
assert 'formalization-v4/' not in workflow
assert 'bash scripts/verify_v4.sh' in workflow or 'run: ./scripts/verify_v4.sh' in workflow
print(json.dumps({'passed':True,'proof_files_unchanged_from_frozen_rc2':len(rows),'historical_files_checked':len(baseline['unchanged_existing_files']),'current_frozen_files_checked':frozen_files_checked,'historical_commit':historical_commit,'author_metadata_maintenance':'provenance/BIBLIOGRAPHY_ORCID_2026-10-04.json','formalization_path':'formalization'},indent=2))
