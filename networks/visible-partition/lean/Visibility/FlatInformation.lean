module
public import Visibility.FlatMoment
public import Visibility.ReverseEntropy

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
universe u v
variable {L : Type u} {C : Type v} [Fintype L] [Fintype C] [DecidableEq C]
    (M : SBM L) (π : Grouping L C) {t s r d : ℝ}

theorem flat_strength (h : ∀ a b, (M.quotient π).kernel a b = d)
    (he : M.Equitable π) (i : L) : M.degree i = d := by
  rw [← M.quotient_degree π he,degree]
  rw [show (M.quotient π).kernel (π.val i) = fun _ => d from funext (h _),expect_const]

theorem flat_relative (hs : 0 < s) (hr : s < r) (hl : M.Classes π (M.leftLaw r).val)
    (hd : 0 < d) (h : ∀ a b, (M.quotient π).kernel a b = d) :
    BoundedKL (observe M s) (observe (M.quotient π) s) := by
  have he := M.classes_equitable π (hs.trans hr) (M.left_max (hs.trans hr)).1 hl
  obtain ⟨e,f,hf,hz,hv,hx⟩ := M.hidden_modes π hs hr hl hd
    (fun a => (M.flat_strength π h he a).le)
  apply LocalMoment.flat_kl hs hr hd h (f := f) hf hz _ hv
  intro a b
  simpa only [Modes.residual,difference,flatten,h] using hx a b

/-- The full non-split information statement for a single visible class.
The fine label count, prior and matrix are arbitrary. -/
theorem one_visible [Subsingleton C] (ht : 0 < t) (hn : t ∉ Splits M.leftRel)
    (hl : M.Classes π (M.leftLaw t).val) :
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    BoundedKL (observe (M.quotient π) t) (observe M t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) := by
  obtain ⟨r,hr,hπ⟩ := M.stronger_partition π ht hn hl
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  obtain ⟨x⟩ := M.inhabited
  let c := π.val x
  let Q := M.quotient π
  have hc (a b : C) : Q.kernel a b = Q.kernel c c := by
    rw [Subsingleton.elim a c,Subsingleton.elim b c]
  have hk := M.flat_relative π (ht.trans hs) hs' hπ (Q.positive c c) hc
  have hm := M.reverse_kl Q ht hs hk
  exact ⟨hm.1,hm.2,M.mutual_of_kl Q ht hs hk⟩

theorem one_visible_of_count (ht : 0 < t) (hn : t ∉ Splits M.leftRel)
    (hl : M.Classes π (M.leftLaw t).val) (hc : Fintype.card C = 1) :
    BoundedKL (observe M t) (observe (M.quotient π) t) ∧
    BoundedKL (observe (M.quotient π) t) (observe M t) ∧
    Mutual (observe M t) (observe (M.quotient π) t) := by
  have : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hc.le
  exact M.one_visible π ht hn hl

theorem one_parameter {D : Type u} [Fintype D] [DecidableEq D] (ρ : Grouping L D)
    {Y : Type*} [MetricSpace Y] {F : Parameter.{u} Y}
    (hc : Estimable F) (ht : 0 < t) (hn : t ∉ Splits M.leftRel)
    (hl : M.Classes ρ (M.leftLaw t).val) (h : Fintype.card D = 1) :
    F L M t = F D (M.quotient ρ) t :=
  hc.same ht ht (M.one_visible_of_count ρ ht hn hl h).2.2.forward

end SBM
end Visibility
