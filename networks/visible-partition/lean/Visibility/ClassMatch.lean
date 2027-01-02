module
public import Visibility.AtomCover
public import Visibility.MarkTransfer

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace RecoveryFit
open SBM ScoreTest
variable {I J : Type*} {j : ℕ} {π : Grouping I (Fin j)} {σ : Grouping J (Fin j)}
    {x : I → ℝ} {y : J → ℝ} {d : ℝ}

def Across {A : Type*} (v : A → ℝ) (f : A → Fin j) (d : ℝ) :=
  ∀ a b, f a ≠ f b → d ≤ |v a-v b|

def Within (x : I → ℝ) (π : Grouping I (Fin j)) (d : ℝ) :=
  ∀ a b, π.val a = π.val b → |x a-x b| ≤ d

theorem match_classes (hd : 0 < d) (ha : Across x π.val (4*d))
    (hb : Across y σ.val (4*d)) (hw : Within x π d)
    (hl : ∀ i, ∃ l, |x i-y l| < d) (hr : ∀ l, ∃ i, |y l-x i| < d) :
    ∃ e : Equiv.Perm (Fin j), Across (Sum.elim x y) (Sum.elim (e ∘ π.val) σ.val) d := by
  choose f hf using hl
  let F := fun c => σ.val (f (point π c))
  have he (a i) (h : |x a-y i| < d) : F (π.val a) = σ.val i := by
    let b := point π (π.val a)
    have hu : |x b-x a| ≤ d := hw _ _ (point_eq _ _)
    by_contra hn
    have hv := hb (f b) i hn
    have h₁ := abs_sub_le (y (f b)) (x b) (y i)
    have h₂ := abs_sub_le (x b) (x a) (y i)
    rw [abs_sub_comm (y (f b)) (x b)] at h₁
    linarith [hf b]
  have hs : Function.Surjective F := by
    intro c
    obtain ⟨l,rfl⟩ := σ.property c
    obtain ⟨i,hi⟩ := hr l
    exact ⟨π.val i,he _ _ (by rwa [abs_sub_comm])⟩
  let e := Equiv.ofBijective F ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
  have hm (a i) (hne : e (π.val a) ≠ σ.val i) : d ≤ |x a-y i| :=
    le_of_not_gt (fun h => hne (he a i h))
  refine ⟨e,?_⟩
  rintro (a|i) (c|l) hn
  · exact (show d ≤ 4*d by linarith).trans (ha a c (fun h => hn (congrArg e h)))
  · exact hm a l hn
  · simpa only [Sum.elim_inr,Sum.elim_inl,abs_sub_comm (x c) (y i)] using hm c i (Ne.symm hn)
  · exact (show d ≤ 4*d by linarith).trans (hb i l hn)

variable {q r D : ℕ} {p X : Fin q → ℝ} {w Y : Fin r → ℝ} {η ε : ℝ}

theorem matched_of_moments {ρ : Grouping (Fin q) (Fin j)} {ν : Grouping (Fin r) (Fin j)}
    (hq : q ≤ D) (hr : r ≤ D) (hX : ∀ a, X a ∈ Set.Icc (0:ℝ) 1)
    (hY : ∀ a, Y a ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ a, η ≤ p a) (hw : ∀ a, η ≤ w a) (hη : 0 < η) (hd : 0 < d) (hd' : d ≤ 1)
    (ha : Across X ρ.val (4*d)) (hb : Across Y ν.val (4*d)) (hc : Within X ρ d)
    (hε : 0 ≤ ε) (hm : ∀ k ≤ 2*D, |moment p X k - moment w Y k| ≤ ε)
    (he : ε < tolerance D η d) :
    ∃ e : Equiv.Perm (Fin j), Across (Sum.elim X Y) (Sum.elim (e ∘ ρ.val) ν.val) d :=
  match_classes hd ha hb hc (cover_uniform hr hY hp hη hd hd' hε hm he)
    (cover_uniform hq hX hw hη hd hd' hε
      (fun k h => by rw [abs_sub_comm]; exact hm k h) he)

end RecoveryFit
end Visibility
