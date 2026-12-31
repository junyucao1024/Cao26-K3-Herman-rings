# Dependencies and licences

The [file inventory](sources.json) records the upstream path and SHA-256 digest of each of the 21 Lean files in [vendor](../vendor), plus the local digest wherever the file changed. The [Lake manifest](../lake-manifest.json) pins ten external packages. The [Lake source list](lake/SOURCE.txt) links to their revisions.

| Library | Attribution and licence |
| --- | --- |
| KAM-dev | [Source and modifications](KAM-dev/SOURCE.txt) · [Licence](KAM-dev/LICENSE) · [Upstream hashes](KAM-dev/upstream.json) · [Port patch](KAM-dev/changes.patch) |
| Tau Ceti | [Source and adaptations](tauceti/SOURCE.txt) · [Licence](tauceti/LICENSE) |
| PalomarTemplate | [Source and modifications](palomar-template/SOURCE.txt) · [Licence](palomar-template/LICENSE) |

The [cohomological equation](../K3HermanRings/Herman/Cohomology.lean) uses Fourier estimates from KAM-dev. The [iteration](../K3HermanRings/Herman/Iteration.lean) uses [Telescope.lean](../vendor/KAM/Apost/Telescope.lean), which extracts a single lemma from [Apost/Limit.lean](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Apost/Limit.lean#L53-L69). The Tau Ceti adaptations in [Labels.lean](../K3HermanRings/Maximal/Labels.lean) and [Limit.lean](../K3HermanRings/Maximal/Limit.lean) carry their own attribution.

Run `python3 scripts/sources.py --packages` to check the inventory, licences and Lake revisions. Add `--kam-dev /path/to/KAM-dev` to compare the original files, patch and extract with the pinned source tree. See the [project licence](../LICENSE) and [NOTICE](../NOTICE).
