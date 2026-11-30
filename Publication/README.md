# Publication checklist — not a release authorization

- [x] Confirm author: Rejnaldo Narkaj; Independent Researcher; ORCID not supplied.
- [x] Create version 4.1 source with attribution and manuscript license; preserve v4 unchanged. The source matches the locally compiled manuscript byte-for-byte (Git blob 6bc5642b923ebed9e98533137d01232787dd708d).
- [x] Apply CC BY 4.0 only to manuscript v4.1.
- [ ] Verify the branch-specific PDF build and PDF file in GitHub.
- [ ] Deposit PDF and optionally LaTeX directly on Zenodo as Publication / Preprint. Use the actual deposit date. Use zenodo-preprint.json as metadata guidance, not a published record.
- [ ] Record the assigned DOI, update the preferred citation and README.
- [ ] Decide software license separately; approve stable release content and verification scope before triggering GitHub-to-Zenodo software archiving.

No DOI or publication date has been invented. The manuscript carries its original date and revision date; Zenodo publication date must reflect the actual deposit. Do not trigger a software release while the license is undecided. The branch does not merge the Lean development branch.

References:
- https://help.zenodo.org/docs/github/describe-software/zenodo-json/
- https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/about-citation-files
