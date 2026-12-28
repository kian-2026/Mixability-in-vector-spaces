# KLS14 reference statement

[Public source at a83ea1f](https://github.com/HongruZhao/KLS15/blob/a83ea1f7d04dbddd881b853b43f5b6a18258b059/lean_14/KLS14.lean)

[KLS14.lean](KLS14.lean) reproduces the public statement from Hongru Zhao’s KLS15 project. The [bundled source tree](../../spectral/lean_14/) contains the same file and its imports. The build uses that tree directly.

The two threshold proofs import specific estimates from this tree. [VerifiedKLS14](../../thresholds/VerifiedKLS14.lean) uses the [13.999 bound](../../spectral/lean_14/KLSConstantImprovement/OriginalQuartic13999Endpoint.lean). [VerifiedKLS25](../../thresholds/VerifiedKLS25.lean) uses the [14.9963 bound](../../spectral/lean_14/ActualKLS149963Endpoints.lean), which implies the required bound of 25. See the [recorded dependencies](../../verification/full/routes.log).

The [upstream notice](KLS-NOTICE.txt) and [license](KLS-LICENSE.txt) are reproduced as supplied. The notice describes both projects in the upstream release. This archive includes its `lean_14` tree. The credits in the notice refer to the respective upstream contributions.
