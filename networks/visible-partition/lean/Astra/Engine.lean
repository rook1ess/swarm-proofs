module

public import Astra.WindowMean

@[expose] public section
noncomputable section
namespace Astra

variable {L : Type*} [Fintype L] (S : Sym L) (t : ℝ)

/-- Data used in the spatial argument. The site experiment can include an
    arbitrary additional centered collection of side observations. -/
structure Engine where
  nonneg : 0 ≤ t
  T : Balanced L → Balanced L
  site : Balanced L → ℝ
  T_cont : Continuous T
  site_cont : Continuous site
  mono : ∀ {x y : Balanced L}, Refines x.val y.val → Refines (T x).val (T y).val
  support : ∀ x y : Balanced L, (Refines x.val y.val ∨ Refines y.val x.val) →
    t * (S.coupling (T x).val y.val - S.coupling (T x).val x.val) ≤ site y - site x

namespace Engine
variable {S t} (E : Engine S t)
def potential (x : Balanced L) := E.site x - t/2*S.coupling x.val x.val
def Preserves := ∀ x : Balanced L, Invariant x.val → Invariant (E.T x).val

theorem potential_cont : Continuous E.potential :=
  E.site_cont.sub (continuous_const.mul (S.coupling_continuous.comp
    (continuous_subtype_val.prodMk continuous_subtype_val)))

end Engine

variable {t} [Nonempty L]
def Sym.rawEngine (ht : 0 ≤ t) : Engine S t where
  nonneg := ht
  T := S.iterateBP ht
  site x := S.ψ t x.val
  T_cont := S.bp_continuous ht
  site_cont := S.ψ_continuous ht
  mono {x y} := S.bp_mono ht x.property y.property
  support x y := S.ψ_support ht x.property y.property

theorem Sym.raw_preserves (ht : 0 ≤ t) : (S.rawEngine ht).Preserves :=
  fun x => S.bp_invariant ht x.property

end Astra
