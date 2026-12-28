# Third-party notices

The [MIT-0 license](LICENSE) applies to the original work, including
`Parisi/Vendor/Inventory`. Other files under `Parisi/Vendor` are modified
copies. Changes include imports, namespaces, compatibility with Lean and
Mathlib, proof adaptations and removal of commentary. The following paths
are relative to `Parisi/Vendor`. References inside upstream notices refer
to the original distributions.

| Path | Source and revision | Terms |
|---|---|---|
| `Atlas` | facebookresearch/atlas-lean `a7a7c83e136c5e622855c0112bc87f9bf81122f8` | Apache-2.0 with the Atlas preface below |
| `BL/FunctionalInequalities` | human-ai-mathematics/kls-lean `e60bc39b18ef691263c66e2dba8d64726f18060d` | Apache-2.0 |
| `BL/SpinGlassOrder`, `Scalar/SpinGlassOrder`, `Spin`, `Volume` | SpinGlassOrder `6931356ab7580433e6f542f5cd0e055700a0f750` | Apache-2.0 |
| `DS` | pmaronow/slowequilibration-palomar `a28aaa336343c4caf43791ababd8ed0ee5c7b58e` | Apache-2.0 and MIT |
| `Fourier` | google-deepmind/formal-papers `6fbdced1be1cb1154052f19f5ca64052e32dc819` | Apache-2.0 |
| `Herbst` | Jiyuan-Tan/CausalSmith `cf971ab5b76aa4202073c54a22a20c810a886aff` | Apache-2.0 |
| `IP` | openai/math `d8a83e95f2784780115951f4e26343f0de305676` | Apache-2.0 |
| `LSI` | hendrydong/FormalizeSampling `3a71cd47319d0ca23f2f2d2a5328c0198bdcfff8` and LeanMachineLearning/LML as credited in `KLChainRule.lean` | Apache-2.0 |
| `Scalar/SKMB` | SpinGlassOrder selection of pmaronow/sk-mean-bias-palomar `7601a9d5ade08066632bc68b9a615e163f2dd02c` | MIT and Apache-2.0 |
| `TV` | StatLean/Stat-Lean `9d93ce137e52679fd3fd715460ab189514825ac2` | StatLean and Formal Learning Theory Kernel terms below |

Of the 49 all-lean modules in `DS`, 40 in `OverlapPaper` originate in the
exchangeable-array development at `f8be5869193f1e9d100f46a4dbadc8ad3a52ae87`.
The other nine share origins in sk-mean-bias-palomar and arbitrary-rsb-palomar
(`5162e2d15b440ce46fd322f20eb429468d601948`). These are `FiniteIntegrability`,
`FiniteKernel`, `FiniteModel`, `L2IntegralBounds`, `L2Moments`, `L2ObservableBound`,
`Mixture`, `MixtureAnalysis` and `ReplicaProcess`.

The SKMB extraction changed namespaces, imports and compiler interfaces.
Its `StochasticCalculus`, `BrownianMotion`, `KolmogorovExtension4`, `Common`,
`Lemmas` and `FourPapersCommon` include Apache-2.0 material from the sources
below. The Gaussian files `GaussianCosh`, `GaussianExpCompare`, `GaussianStein`,
`GaussianConcentration1D`, `ParisiOperatorGrowth` and `Targets/CascadeDeriv`
credit the ParisiFormula project.

| Retained source | Attribution and license | License reference |
| --- | --- | --- |
| `StochasticCalculus/` | Copyright (c) 2026 Ezzeri Esa. Author Ezzeri Esa. Apache-2.0. | [savarin/lean-stochastic-calculus](https://github.com/savarin/lean-stochastic-calculus/blob/bde839683ba3cf1bf149355a40e9de9522babe92/LICENSE) |
| `BrownianMotion/` | Notice-bearing files attribute Rémy Degenne (2025 or 2026) and Etienne Marion (2025). Apache-2.0. | [RemyDegenne/brownian-motion](https://github.com/RemyDegenne/brownian-motion/blob/a7ad7af662044313bc80a7c0756360fb3745f931/LICENSE) |
| `KolmogorovExtension4/` | Copyright (c) 2023 Rémy Degenne. Authors Rémy Degenne and Peter Pfaffelhuber. Apache-2.0. | [RemyDegenne/kolmogorov_extension4](https://github.com/RemyDegenne/kolmogorov_extension4/blob/7d76e184c3d2138a2741baf923b57e9a01b9cf25/LICENSE) |
| Notice-bearing files in `Common/` and `Lemmas/` | Copyright notices attribute Matteo Cipollina (2025 or 2026), or Rémy Degenne (2025) and Matteo Cipollina (2026). Apache-2.0. The RSAT notice specifically covers portions of `Lemmas/SpinGlass/`. | [or4nge19/SpinGlass](https://github.com/or4nge19/SpinGlass/blob/dc1d3820af6e443c09bd1177ec3e409cf0640d5c/LICENSE), [RSAT notice at the upstream revision](https://github.com/njimaMath/research_public/blob/f3b34d2071d9cde5262c6672b6ebab132d4a7b43/RSAT/NOTICE) |
| Apache-derived adaptations in `FourPapersCommon/` | Apache-2.0. | [Source notices](https://github.com/pmaronow/sk-mean-bias-palomar/blob/7601a9d5ade08066632bc68b9a615e163f2dd02c/THIRD_PARTY_NOTICES.md) |

## Atlas

```text
ATLAS source attribution for the retained MathlibExt modules

Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

The source license and its preface are reproduced in LICENSE in this directory.
The StdSimplex module credits Meta Muse and Tsutomu Okano (@toskua).

Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models
```

## SpinGlassOrder

```text
SpinGlassOrder Lean formalization

New formalization code is distributed under Apache-2.0. See LICENSE.

SKMB/ contains an extraction from sk-mean-bias-palomar at commit
7601a9d5ade08066632bc68b9a615e163f2dd02c. The donor's original code is MIT
licensed, copyright (c) 2026 P. M. Aronow and Patrick Lopatto. The MIT grant is
in SKMB/LICENSE. SKMB/LICENSES/ and SKMB/THIRD_PARTY_NOTICES.md preserve the
licenses and attribution notices for the third-party code in the donor tree.
SKMB/PROVENANCE.md records the source paths and changes made for this extraction.

The Lake dependency functional-inequalities is supplied by the kls-lean
contributors under Apache-2.0. lake-manifest.json pins the repository at
e60bc39b18ef691263c66e2dba8d64726f18060d and the formalization/ subdirectory.
Its license accompanies the pinned dependency checkout.
https://github.com/human-ai-mathematics/kls-lean/blob/e60bc39b18ef691263c66e2dba8d64726f18060d/LICENSE
```

## Slow Equilibration

```text
Slow Equilibration and Persistent Stationary Correlations in Spherical Spin Glasses

Upstream attribution for the retained all-lean selection

Project Lean code and documentation retain the Apache License, Version 2.0.

The upstream distribution includes all-lean foundations from
4b5409b513d8ae9160b29401bff2ce6d3e95e5f1, under the MIT license.
Copyright (c) 2026 P. M. Aronow

This distribution adapts 49 of those files. See LICENSES/all-lean/LICENSE
and the accompanying component licenses. THIRD_PARTY_NOTICES.md at the
repository root identifies the sources for these modules.
```

## Causalean

```text
Causalean
Copyright 2026 Jiyuan Tan

This product includes software developed as part of the Causalean project
(https://github.com/Jiyuan-Tan/CausalSmith), a Lean 4 library laying foundations
for the formalization of causal inference, together with the CausalSmith
theorem-generation pipeline.

This software is licensed under the Apache License, Version 2.0 (see LICENSE).

   Copyright 2026 Jiyuan Tan

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

## RSAT

```text
RSAT

Portions of Lemmas/SpinGlass/ are derived from or adapted from the
or4nge19/SpinGlass project (https://github.com/or4nge19/SpinGlass), licensed
under the Apache License, Version 2.0.

Existing copyright and license headers in the derived files are retained.
```

## MIT license for all-lean

```text
MIT License

Copyright (c) 2026 P. M. Aronow

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

This license covers new consolidation code and documentation. Imported files
retain their original licensing terms and notices, recorded in LICENSES/ and
provenance/source-origins.json.
```

## MIT license for sk-mean-bias-palomar and arbitrary-rsb-palomar

```text
MIT License

Copyright (c) 2026 P. M. Aronow and Patrick Lopatto

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## Apache License 2.0

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

## StatLean license

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship made available under
      the License, as indicated by a copyright notice that is included in
      or attached to the work (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean, as submitted to the Licensor for inclusion
      in the Work by the copyright owner or by an individual or Legal Entity
      authorized to submit on behalf of the copyright owner. For the purposes
      of this definition, "submitted" means any form of electronic, verbal,
      or written communication sent to the Licensor or its representatives,
      including but not limited to communication on electronic mailing lists,
      source code control systems, and issue tracking systems that are managed
      by, or on behalf of, the Licensor for the purpose of discussing and
      improving the Work, but excluding communication that is conspicuously
      marked or otherwise designated in writing by the copyright owner as
      "Not a Contribution."

      "Contributor" shall mean Licensor and any Legal Entity on behalf of
      whom a Contribution has been received by the Licensor and subsequently
      incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a cross-claim
      or counterclaim in a lawsuit) alleging that the Work or any
      Contribution embodied within the Work constitutes direct or contributory
      patent infringement, then any patent licenses granted to You under
      this License for that Work shall terminate as of the date such
      litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or Derivative Works
          a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, You must include a readable copy of the attribution
          notices contained within such NOTICE file, in at least one of the
          following places: within a NOTICE text file distributed as part of
          the Derivative Works; within the Source form or documentation, if
          provided along with the Derivative Works; or, within a display
          generated by the Derivative Works, if and wherever such third-party
          notices normally appear. The contents of the NOTICE file are for
          informational purposes only and do not modify the License. You may
          add Your own attribution notices within Derivative Works that You
          distribute, alongside or as an addendum to the NOTICE text from the
          Work, provided that such additional attribution notices cannot be
          construed as modifying the License.

      You may add Your own license statement for Your modifications and
      may provide additional grant of rights to use, copy, modify, merge,
      publish, distribute, sublicense, and/or sell copies of the Work,
      as permitted under this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or reproducing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or exemplary damages of any character arising as a result
      of this License or out of the use or inability to use the Work
      (including but not limited to damages for loss of goodwill, work
      stoppage, computer failure or malfunction, or all other commercial
      damages or losses), even if such Contributor has been advised of the
      possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer, and
      charge a fee for, acceptance of support, warranty, indemnity, or
      other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may offer only
      conditions consistent with this License. You may add additional
      exclusion of warranty clauses, if such exclusions conflict with this
      License, or if required to do so for any reason. You should read all
      applicable laws and regulations before distributing your Work.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format in question. You may also add
      additional terms or conditions for use.

   Copyright 2024 Junwei Lu

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

## Formal Learning Theory Kernel license and notice

```text
                              Apache License
                        Version 2.0, January 2004
                     http://www.apache.org/licenses/

TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

1. Definitions.

   "License" shall mean the terms and conditions for use, reproduction,
   and distribution as defined by Sections 1 through 9 of this document.

   "Licensor" shall mean the copyright owner or entity authorized by the
   copyright owner that is granting the License.

   "Legal Entity" shall mean the union of the acting entity and all other
   entities that control, are controlled by, or are under common control
   with that entity.

   "You" (or "Your") shall mean an individual or Legal Entity exercising
   permissions granted by this License.

   "Source" form shall mean the preferred form for making modifications.

   "Object" form shall mean any form resulting from mechanical transformation
   or translation of a Source form.

   "Work" shall mean the work of authorship made available under the License.

   "Derivative Works" shall mean any work that is based on the Work.

   "Contribution" shall mean any work of authorship submitted to the Licensor
   for inclusion in the Work.

   "Contributor" shall mean Licensor and any Legal Entity on behalf of whom
   a Contribution has been received by the Licensor.

2. Grant of Copyright License. Subject to the terms and conditions of this
   License, each Contributor hereby grants to You a perpetual, worldwide,
   non-exclusive, no-charge, royalty-free, irrevocable copyright license to
   reproduce, prepare Derivative Works of, publicly display, publicly
   perform, sublicense, and distribute the Work and such Derivative Works
   in Source or Object form.

3. Grant of Patent License. Subject to the terms and conditions of this
   License, each Contributor hereby grants to You a perpetual, worldwide,
   non-exclusive, no-charge, royalty-free, irrevocable patent license to
   make, have made, use, offer to sell, sell, import, and otherwise transfer
   the Work.

4. Redistribution. You may reproduce and distribute copies of the Work or
   Derivative Works thereof in any medium, with or without modifications,
   and in Source or Object form, provided that You meet the following
   conditions:

   (a) You must give any other recipients of the Work or Derivative Works
       a copy of this License; and

   (b) You must cause any modified files to carry prominent notices stating
       that You changed the files; and

   (c) You must retain, in the Source form of any Derivative Works that You
       distribute, all copyright, patent, trademark, and attribution notices
       from the Source form of the Work; and

   (d) If the Work includes a "NOTICE" text file, You must include a
       readable copy of the attribution notices contained within such
       NOTICE file.

5. Submission of Contributions. Unless You explicitly state otherwise, any
   Contribution intentionally submitted for inclusion in the Work by You to
   the Licensor shall be under the terms and conditions of this License.

6. Trademarks. This License does not grant permission to use the trade
   names, trademarks, service marks, or product names of the Licensor.

7. Disclaimer of Warranty. The Work is provided on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.

8. Limitation of Liability. In no event shall any Contributor be liable to
   You for damages, including any direct, indirect, special, incidental, or
   consequential damages of any character arising as a result of this
   License or out of the use or inability to use the Work.

9. Accepting Warranty or Additional Liability. While redistributing the
   Work or Derivative Works thereof, You may choose to offer, and charge a
   fee for, acceptance of support, warranty, indemnity, or other liability
   obligations consistent with this License.

END OF TERMS AND CONDITIONS

Copyright (c) 2026 Dhruv Gupta

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing
permissions and limitations under the License.

===========================================================================
NOTICE: PRIOR ART DISCLOSURE AND CITATION REQUEST
===========================================================================

This repository constitutes prior art in the following domains as of the
dates recorded in the git history (earliest commit: March 18, 2026):

1. FORMAL VERIFICATION OF LEARNING THEORY
   Machine-checked proofs of the Fundamental Theorem of Statistical
   Learning (5-way equivalence), the Littlestone characterization of
   online learnability, Gold's theorem on identification in the limit,
   and all paradigm separation theorems with constructive witnesses.

2. TYPE-THEORETIC STRUCTURE OF COMPUTATIONAL LEARNING
   Discovery and formal documentation of structural fractures and
   design tradeoffs in the type theory of computational learning,
   revealed by forcing the field through a dependently typed proof
   assistant.

3. MEASURE-THEORETIC CORRECTIONS TO TEXTBOOK LEARNING THEORY
   Formal proofs that: (a) the No-Free-Lunch theorem is provably false
   for finite domains; (b) the standard branch-wise Littlestone tree
   definition admits a counterexample; (c) uniform convergence for
   uncountable concept classes requires NullMeasurableSet, not
   MeasurableSet; (d) quantifier ordering in uniform convergence is
   load-bearing for distribution-free guarantees.

4. AI-ASSISTED FORMAL MATHEMATICS METHODOLOGY
   The methodology of type-architecture-first proof discovery using
   frontier language models (premise creation followed by supervised
   proof search within a pre-validated type structure).

5. FORMALIZATION TECHNIQUES FOR UNCOUNTABLE STRUCTURES
   The measurable inner event pattern, NullMeasurableSet integration
   lemmas, 7/12-fraction Chebyshev boosting, doubled-count arithmetic
   normalization, and three-step pullback chains for product-space
   measure transport.

CITATION: If you use, adapt, or build upon this work in any publication,
software, or derivative work, please cite:

  Gupta, D. (2026). Formal Learning Theory Kernel: Lean4 Formalization
  of the Fundamental Theorem of Statistical Learning.
  https://github.com/Zetetic-Dhruv/formal-learning-theory-kernel

  @software{gupta2026flt_kernel,
    author = {Gupta, Dhruv},
    title  = {Formal Learning Theory Kernel: {Lean4} Formalization
              of the Fundamental Theorem of Statistical Learning},
    year   = {2026},
    url    = {https://github.com/Zetetic-Dhruv/formal-learning-theory-kernel}
  }
```
