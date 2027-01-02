module
public import Visibility.ComparePriors
public import Visibility.JointVariance
public import Visibility.ModelSpace

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace SBM
open Perturb Astra.Binary
variable {L : Type*} [Fintype L] (M N : SBM L) {n : ℕ} {b t D δ : ℝ}

def Close (δ : ℝ) : Prop := (∀ i, |M.prior.weight i - N.prior.weight i| ≤ δ) ∧
    ∀ i j, |M.kernel i j - N.kernel i j| ≤ δ

theorem Close.symm (h : M.Close N δ) : N.Close M δ :=
  ⟨fun i => by rw [abs_sub_comm]; exact h.1 i,fun i j => by rw [abs_sub_comm]; exact h.2 i j⟩

theorem close_eventually (hδ : 0 < δ) : ∀ᶠ N in 𝓝 M, M.Close N δ := by
  have he {f : SBM L → ℝ} (hf : Continuous f) : ∀ᶠ N in 𝓝 M, |f M - f N| ≤ δ := by
    filter_upwards [Metric.tendsto_nhds.mp (hf.tendsto M) _ hδ] with N hn
    rw [Real.dist_eq,abs_sub_comm] at hn
    exact hn.le
  exact (eventually_all.mpr (fun i => he (prior_cont i))).and
    (eventually_all.mpr fun i => eventually_all.mpr fun j => he (kernel_cont i j))

theorem channel_change (hn : 0 < (n:ℝ)) (sm : Small (t/n) b)
    (hm : ∀ i j, M.kernel i j ≤ b) (hh : ∀ i j, N.kernel i j ≤ b) (hδ : 0 ≤ δ)
    (hc : M.Close N δ) (hD : 0 ≤ D) {F : Graph n → ℝ} (hf : Osc F (fun _ => D))
    (x : Labels n L) :
    |(M.channel t x).expect F - (N.channel t x).expect F| ≤ (n:ℝ)*(t*δ*D) := by
  have hv : Bounded (M.weights n) b := fun _ _ => ⟨M.positive _ _,hm _ _⟩
  have hw : Bounded (N.weights n) b := fun _ _ => ⟨N.positive _ _,hh _ _⟩
  rw [Model.channel_eq,Model.channel_eq]
  apply (compare_products (fun i => Set.Ioo_subset_Icc_self (valid sm hv x i))
    (fun i => Set.Ioo_subset_Icc_self (valid sm hw x i)) hf).trans
  have he (e : Edge n) : |t/n*M.weights n x e - t/n*N.weights n x e| * D ≤ (t/n)*δ*D := by
    rw [← mul_sub,abs_mul,abs_of_pos sm.pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc.2 _ _) sm.pos.le) hD
  have ha := Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => he i)
  rw [Finset.card_univ,nsmul_eq_mul] at ha
  apply ha.trans
  apply (mul_le_mul_of_nonneg_right (edge_count n) (mul_nonneg (mul_nonneg sm.pos.le hδ) hD)).trans
  exact le_of_eq (by field_simp)

def changeFactor (L : Type*) [Fintype L] (b t D : ℝ) := Fintype.card L*(t*b*D+D) + t*D

theorem joint_change (hn : 0 < (n:ℝ)) (sm : Small (t/n) b)
    (hm : ∀ i j, M.kernel i j ≤ b) (hh : ∀ i j, N.kernel i j ≤ b) (hδ : 0 ≤ δ)
    (hc : M.Close N δ) (hD : 0 ≤ D) {F : Sample n L → ℝ} (hf : Changes F D) :
    |(M.joint n t).expect F - (N.joint n t).expect F| ≤ n * (changeFactor L b t D * δ) := by
  rw [Model.joint,Model.joint,expect_bind,expect_bind]
  apply (abs_sub_le _ ((N.iid n).expect fun x => (M.channel t x).expect fun g => F (x,g)) _).trans
  have hu := compare_iid hc.1 (M.label_change hn sm hm hD hf)
  rw [Fintype.card_fin] at hu
  have ht := abs_expect_le (N.iid n) (f := fun x =>
    (M.channel t x).expect (fun g => F (x,g)) - (N.channel t x).expect (fun g => F (x,g)))
    (fun x => M.channel_change N hn sm hm hh hδ hc hD (hf.1 x) x)
  rw [expect_sub] at ht
  apply (add_le_add hu ht).trans
  exact le_of_eq (by unfold changeFactor; ring)

theorem prob_change (hn : 0 < (n:ℝ)) (sm : Small (t/n) b)
    (hm : ∀ i j, M.kernel i j ≤ b) (hh : ∀ i j, N.kernel i j ≤ b) (hδ : 0 ≤ δ)
    (hc : M.Close N δ) (A : Sample n L → Prop) :
    |prob (M.joint n t) A - prob (N.joint n t) A| ≤ n * (changeFactor L b t 1 * δ) := by
  have he (a c) : |hit A a - hit A c| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(hit_mem A a).1,(hit_mem A a).2,(hit_mem A c).1,(hit_mem A c).2]
  exact M.joint_change N hn sm hm hh hδ hc zero_le_one (F := hit A)
    ⟨fun _ _ _ _ _ => he _ _,fun _ _ _ _ _ => he _ _⟩

end SBM
end Visibility
