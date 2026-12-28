import KantorovichCompact
import KantorovichLimit

/-!
# Static duality for the squared Euclidean transport cost

For two probability laws with finite second moments, an upper bound
for every bounded continuous potential pair gives the identical upper
bound on the infimum over actual couplings.
-/
set_option autoImplicit false
namespace ConvexMix.Kantorovich

theorem static_dual : Stein.StaticDual :=
  static_of_compact (fun d => compact_dual (ClipSpace d))

end ConvexMix.Kantorovich
