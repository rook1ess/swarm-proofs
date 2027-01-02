module
public import Visibility.GroupsTasks
public import Visibility.TailsGain

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-! A long store of marks and many thin slots lose little information against the
marks they stand for. -/

set_option linter.unusedSectionVars false

namespace Side
universe u v w
variable {L : Type u} [Fintype L] {Y : Type v} {Z : Type w} [Fintype Y] [Fintype Z]
  (W : Side L Y) (V : Side L Z) (M : SBM L) {a : M.Domain} {θ : ℝ}

/-- The information about the label itself adds up over independent channels. -/
theorem append_top : (W.append V).average M.top.val =
    W.average M.top.val+V.average M.top.val := by
  rw [average_top,average_top,average_top,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_add]
  congr 1
  refine (chain_equiv (Equiv.refl (Y × Z)) ((W.append V).kernel a) (W.append V).base (W.kernel a)
    W.base (fun _ => V.kernel a) V.base (fun _ => rfl) (fun _ => rfl) (W.positive a) W.full
    (fun _ => V.positive a) V.full).trans ?_
  rw [expect_const]

/-- No observation at all. -/
def noneIso (V : Fin 0 → Side L Y) : (Side.tensor V).Iso (empty L) where
  e := Equiv.ofUnique _ _
  channel a y := by
    have h₁ : ((Side.tensor V).kernel a).weight y = 1 :=
      Fin.prod_univ_zero fun i => ((V i).kernel a).weight (y i)
    have h₂ : ((empty L).kernel a).weight (Equiv.ofUnique (Fin 0 → Y) Unit y) = 1 := by
      simp [empty,uniform]
    rw [h₁,h₂]
  base y := by
    have h₁ : (Side.tensor V).base.weight y = 1 :=
      Fin.prod_univ_zero fun i => (V i).base.weight (y i)
    have h₂ : (empty L).base.weight (Equiv.ofUnique (Fin 0 → Y) Unit y) = 1 := by
      simp [empty,uniform]
    rw [h₁,h₂]

variable {W V} in
theorem Iso.average_eq (e : W.Iso V) (μ : Law L) : W.average μ = V.average μ := by
  unfold average
  simp only [e.cost_eq]

theorem tensor_top (m : ℕ) : (Side.tensor fun _ : Fin m => V).average M.top.val =
    m*V.average M.top.val := by
  induction m with
  | zero =>
    rw [(noneIso fun _ : Fin 0 => V).average_eq,average_top]
    simp [Pin.KL,empty,uniform,expect]
  | succ m ih =>
    rw [← (Side.split_tensor fun _ : Fin (m+1) => V).average_eq,append_top,ih]
    push_cast
    ring

variable {V M}

theorem tensor_below (hθ : 0 ≤ θ) (h : V.Below M a θ) (m : ℕ) :
    (Side.tensor fun _ : Fin m => V).Below M a (m*θ) := by
  induction m with
  | zero =>
    have h₀ : (empty L).Below M a (((0:ℕ):ℝ)*θ) := by
      rw [Nat.cast_zero,zero_mul]
      exact empty_below le_rfl
    exact Below.iso (noneIso fun _ : Fin 0 => V) h₀
  | succ m ih =>
    have e : ((m+1:ℕ):ℝ)*θ = θ+m*θ := by push_cast; ring
    rw [e]
    exact Below.iso (Side.split_tensor fun _ : Fin (m+1) => V).symm
      (Below.append hθ (by positivity) h ih)

end Side

namespace Route
open Marks Side
open scoped SBM
universe u
variable {L C : Type u} [Fintype L]

theorem little_loss (M : SBM L) : LittleLoss M := by
  intro T θ η a hθ hη
  let P := M.pair M.top a
  obtain ⟨B,hB⟩ := single_gain.{u,0} M
  obtain ⟨N₀,hN₀⟩ := full_gain.{u,0} M θ hθ (η/4) (by positivity)
  let D := 3*|P|+|B| * |T|+1
  have hD : 0 < D := by positivity
  refine ⟨η/(4*(|T|+1)),N₀,min 1 (η/(4*D)),by positivity,by positivity,?_⟩
  intro A hA hgain S hS hN μ hμ hle x hx m h₁ h₂
  subst hS
  have hm : 0 ≤ m*μ := by positivity
  have hT : 0 < T := by linarith
  have hθm : S.θ+m*μ ≤ T-x := by linarith
  have hμ₁ : μ ≤ 1 := hle.trans (min_le_left _ _)
  have hμ₂ : D*μ ≤ η/4 := by
    have h : μ ≤ η/(4*D) := hle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  constructor
  · refine Below.mono (add_nonneg S.hθ.le hm) hθm (Below.append S.hθ.le hm ?_ ?_)
    · exact handful_below.{u,0} M A.ν A.w S.θ (Finset.range (S.N+1)) A.pos S.hθ a hA
    · exact tensor_below hμ.le (handful_below.{u,0} M A.ν A.w μ {1} A.pos hμ a hA) m
  · have s₁ : S.θ*gain M A.ν A.w-η/4 ≤ (store M S A).average M.top.val :=
      hN₀ S.N hN A.ν A.w A.pos
    have s₂ : μ*gain M A.ν A.w-B*μ^2 ≤ (slot M hμ A).average M.top.val :=
      hB A.ν A.w μ A.pos hμ hμ₁
    have e : (bare M S hμ A m).average M.top.val =
        (store M S A).average M.top.val+m*(slot M hμ A).average M.top.val := by
      unfold bare
      rw [append_top,tensor_top]
    rw [e]
    let g := gain M A.ν A.w
    let q := S.θ+m*μ
    have hq : 0 ≤ q := add_nonneg S.hθ.le hm
    have hqT : q ≤ T := by linarith
    have s₃ := mul_le_mul_of_nonneg_left s₂ (Nat.cast_nonneg (α := ℝ) m)
    have s₄ : q*(P-η/(4*(|T|+1))) ≤ q*g := mul_le_mul_of_nonneg_left hgain hq
    have s₅ : q*(η/(4*(|T|+1))) ≤ η/4 := by
      rw [abs_of_pos hT,mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have s₆ : m*μ*(B*μ) ≤ |B| * |T| * μ := by
      have hmT : m*μ ≤ T := by linarith [S.hθ]
      have c₁ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_abs_self B) hμ.le) hm
      have c₂ := mul_le_mul_of_nonneg_right hmT (by positivity : 0 ≤ |B| * μ)
      rw [abs_of_pos hT]
      linarith
    have s₇ : (T-x-q)*P ≤ 3*|P| * μ := by
      have h0 : 0 ≤ T-x-q := by linarith
      have h3 : T-x-q ≤ 3*μ := by
        have : x+S.θ+(m+3)*μ = x+q+3*μ := by ring
        linarith
      have h := mul_le_mul_of_nonneg_left (le_abs_self P) h0
      have h' := mul_le_mul_of_nonneg_right h3 (abs_nonneg P)
      linarith
    have e₁ : (T-x)*P = (T-x-q)*P+q*P := by ring
    have e₂ : D*μ = 3*|P| * μ+|B| * |T| * μ+μ := by simp only [D]; ring
    have e₃ : q*g = S.θ*g+m*(μ*g-B*μ^2)+m*μ*(B*μ) := by simp only [q]; ring
    change (T-x)*P-_ ≤ η
    rw [e₁]
    have : q*P ≤ q*g+η/4 := by linarith [mul_sub q P (η/(4*(|T|+1)))]
    linarith

end Route
end Visibility
