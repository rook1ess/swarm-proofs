module
public import Visibility.EntropyTangent

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace ReplicaMetric
open Real Visibility.Star
variable {L : Type*} [Fintype L] {k : ℕ} {d b r : ℝ} {g h : L → ℝ}

variable [DecidableEq L] (hd : 0 < d) (hb : d < b) (hr : 1 ≤ r)

include hb hr

theorem cover_gradient (hg : Box d b g) (j : L) :
    Covered hd b r (fun D => D (gradient hd g j)) := by
  obtain ⟨c,a,hc,ha,hg'⟩ := path_range hb hg j
  let p := along g j c
  let F := fun s (D : Dual L) => D (entropyTest hd (p s))
  let G := fun s (D : Dual L) => c*D (gradient hd (p s) j)
  let H := fun s (D : Dual L) => c*(c*D (raw hd (p s) (word j j)))
  have he : Covered hd b r (G 0) := by
    apply Covered.derivative hb.le hr ha (F := F) (H := H)
      (C := |c| * (|c| * (r^2/d^2))) (by positivity)
    · exact fun _ hs => Covered.entropy hd hb.le hr (hg' _ hs)
    · exact fun D s hs => probe_slope D hd j c s (hg' _ hs)
    · exact fun D s hs => (gradient_slope D hd j j c s (hg' _ hs)).const_mul c
    intro D s hs
    change |c*(c*D (raw hd (p s) (word j j)))| ≤ _
    rw [abs_mul,abs_mul,mul_assoc (|c|),mul_assoc (|c|)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (raw_bound D hd hb.le hr (hg' _ hs) (word j j)) (abs_nonneg _))
      (abs_nonneg _)
  simp only [G,p,along_zero] at he
  exact Covered.cancel hb.le hr hc he

theorem cover_differential
    (f : (L → ℝ) → C(Msg L,ℝ)) (j : L) (x : Fin (k+2) → L) {B : ℝ} (hB : B ≠ 0)
    (cov : ∀ w, Box d b w → Covered hd b r (fun D => D (f w)))
    (diff : ∀ (D : Dual L) (w : L → ℝ) (c s : ℝ), Box d b (along w j c s) →
      HasDerivAt (fun t => D (f (along w j c t))) ((B*c)*D (raw hd (along w j c s) x)) s)
    (hg : Box d b g) :
    Covered hd b r (fun D => D (raw hd g x)) := by
  obtain ⟨c,a,hc,ha,hg'⟩ := path_range hb hg j
  let p := along g j c
  let F := fun s (D : Dual L) => D (f (p s))
  let G := fun s (D : Dual L) => B*c*D (raw hd (p s) x)
  let U := -((k:ℝ)+1)*c
  let H := fun s (D : Dual L) => B*c*(U*D (raw hd (p s) (headLabel j x)))
  have hr' := zero_lt_one.trans_le hr
  have he : Covered hd b r (G 0) := by
    apply Covered.derivative hb.le hr ha (F := F) (H := H)
      (C := |B*c| * (|U| * (r^(k+3)/d^(k+3)))) (by positivity)
    · exact fun _ hs => cov _ (hg' _ hs)
    · exact fun D s hs => diff D g c s (hg' _ hs)
    · exact fun D s hs => (raw_eval_deriv D hd j c s (hg' _ hs) x).const_mul _
    intro D s hs
    unfold H
    rw [abs_mul (B*c),abs_mul U,mul_assoc (|B*c|),mul_assoc (|U|)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (raw_bound D hd hb.le hr (hg' _ hs) (headLabel j x)) (abs_nonneg _)) (abs_nonneg _)
  simp only [G,p,along_zero] at he
  exact Covered.cancel hb.le hr (mul_ne_zero hB hc) he

theorem cover_pair (hg : Box d b g) (j i : L) :
    Covered hd b r (fun D => D (raw hd g (word j i))) := by
  apply cover_differential hd hb hr (fun w => gradient hd w i) j (word j i) one_ne_zero
    (fun _ hw => cover_gradient hd hb hr hw i) _ hg
  intro D w c s hs
  rw [one_mul]
  exact gradient_slope D hd j i c s hs

end ReplicaMetric
end Visibility
