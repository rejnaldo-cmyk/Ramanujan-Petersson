# Publication checklist — not a release authorization

1. Confirm the bibliographic author name and optional ORCID/affiliation; replace the provisional GitHub handle in both citation files.
2. Add the confirmed name to the manuscript in a new revision, regenerate PDF from LaTeX, and verify layout and hashes. Preserve the existing v4 files unchanged.
3. Confirm an explicit reuse license for the manuscript and, separately, for original software. Zenodo may apply its default license if no license is specified, so do not trigger archiving until this is settled.
4. Deposit the attributed manuscript directly on Zenodo as Publication / Preprint; use the actual publication date. Record the assigned DOI, not a placeholder.
5. Update CITATION.cff preferred-citation with the preprint DOI; change its resource type to the appropriate published-preprint citation representation if needed.
6. For the companion software, choose an immutable stable commit with explicit verification scope and create a GitHub release only after approval. Update .zenodo.json with the approved creator, license, accurate release description, and related preprint DOI.
7. Verify the Zenodo record and DOI after ingestion, then link it from README and CITATION.cff.

This branch is based on the manuscript-only main branch. It does not merge the Lean development branch. The current metadata is a preparation for a later stable release and must not be used to publish an archive as-is.

References:
- https://help.zenodo.org/docs/github/describe-software/zenodo-json/
- https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/about-citation-files
