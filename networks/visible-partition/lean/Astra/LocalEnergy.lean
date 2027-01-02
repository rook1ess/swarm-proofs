module

public import Astra.Profile

@[expose] public section
noncomputable section
namespace Astra.Chain
open Filter Topology

theorem avg_sub (w : ℕ) (f g : ℤ → ℝ) (i : ℤ) :
    avg w (fun j => f j - g j) i = avg w f i - avg w g i := by
  rw [avg, Finset.sum_sub_distrib,sub_div]; rfl

theorem avg_add (w : ℕ) (f g : ℤ → ℝ) (i : ℤ) :
    avg w (fun j => f j + g j) i = avg w f i + avg w g i := by
  rw [avg, Finset.sum_add_distrib,add_div]; rfl

variable {L : Type*} [Fintype L] (S : Sym L)

def cc (a b : Balanced L) := S.coupling a.val b.val

theorem cc_symm (a b : Balanced L) : cc S a b = cc S b a := S.coupling_comm _ _
theorem cc_mono [Nonempty L] {a b : Balanced L} (h : Refines a.val b.val) (c : Balanced L) :
    cc S a c ≤ cc S b c := S.coupling_inc h c.property

theorem cc_cont : Continuous (fun p : Balanced L × Balanced L => cc S p.1 p.2) :=
  S.coupling_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

theorem cc_mean (w : ℕ) (x : Profile L) (i : ℤ) (b : Balanced L) :
    cc S (mean w x i) b = avg w (fun j => cc S (x j) b) i :=
  mean_int w x i (S.probe_cont b.val)

theorem mean_cc (w : ℕ) (x : Profile L) (i : ℤ) (b : Balanced L) :
    cc S b (mean w x i) = avg w (fun j => cc S b (x j)) i := by
  rw [cc_symm,cc_mean]
  simp only [cc_symm S b]

def A {t : ℝ} (E : Engine S t) (w : ℕ) (x : Profile L) (i : ℤ) :=
  E.site (mean w x i) - t/2 * cc S (x i) (mean w x i)

def gap (x y : Profile L) (i j : ℤ) := cc S (y i) (x j) - cc S (x i) (x j)
def flow (x y : Profile L) (i j : ℤ) := gap S x y j i - gap S x y i j
def flux (w : ℕ) (x y : Profile L) (i : ℤ) := avg w (flow S x y i) i

theorem flux_eq (w : ℕ) (x y : Profile L) (i : ℤ) :
    flux S w x y i = cc S (x i) (mean w y i) - cc S (y i) (mean w x i) := by
  have he : flow S x y i = fun j => cc S (y j) (x i) - cc S (y i) (x j) := by
    ext j
    unfold flow gap
    rw [cc_symm S (x j)]; ring
  rw [flux,he,avg_sub,cc_symm S (x i),cc_mean,mean_cc]

theorem A_shift {t : ℝ} (E : Engine S t) (w : ℕ) (x : Profile L) (i d : ℤ) :
    A S E w x (i+d) = A S E w (fun j => x (j+d)) i := by
  simp only [A,mean_shift]

variable {t : ℝ} (E : Engine S t) (w : ℕ)
theorem A_cont (i : ℤ) : Continuous (fun x : Profile L => A S E w x i) :=
  ((E.site_cont).comp (mean_cont w i)).sub
    (continuous_const.mul ((cc_cont S).comp ((continuous_apply i).prodMk (mean_cont w i))))

theorem A_limit {x : Profile L} {b : Balanced L} (h : Tendsto x atTop (𝓝 b)) :
    Tendsto (A S E w x) atTop (𝓝 (E.potential b)) :=
  ((E.site_cont).continuousAt.tendsto.comp (mean_limit w h)).sub
    (tendsto_const_nhds.mul ((cc_cont S).continuousAt.tendsto.comp (h.prodMk_nhds (mean_limit w h))))

theorem A_gain {x y : Profile L} (h : Le x y) {i : ℤ}
    (hy : E.T (mean w x i) = y i) :
    t/2 * flux S w x y i ≤ A S E w y i - A S E w x i := by
  let u := mean w x i
  let v := mean w y i
  have hm := mean_mono w h i
  have he := E.support u v (Or.inl hm)
  change t * (cc S (E.T u) v - cc S (E.T u) u) ≤ _ at he
  rw [show E.T u = y i from hy] at he
  have hp : cc S (x i) v - cc S (x i) u ≤ cc S (y i) v - cc S (y i) u :=
    S.polarize hm (h i)
  rw [flux_eq,A,A]
  change t/2 * (cc S (x i) v - cc S (y i) u) ≤
    (E.site v - t/2 * cc S (y i) v) - (E.site u - t/2 * cc S (x i) u)
  linarith [mul_le_mul_of_nonneg_left hp E.nonneg]

theorem A_upper {x y : Profile L} (h : Le x y) {i : ℤ}
    (hy : Refines (E.T (mean w y i)).val (y i).val) :
    A S E w y i - A S E w x i ≤ t/2 *
      (flux S w x y i + ((cc S (y i) (mean w y i) - cc S (x i) (mean w y i)) -
        (cc S (y i) (mean w x i) - cc S (x i) (mean w x i)))) := by
  let u := mean w x i
  let v := mean w y i
  have hm := mean_mono w h i
  have he := E.support v u (Or.inr hm)
  change t * (cc S (E.T v) u - cc S (E.T v) v) ≤ _ at he
  have hp : cc S (E.T v) v - cc S (E.T v) u ≤
      cc S (y i) v - cc S (y i) u := S.polarize hm hy
  rw [flux_eq,A,A]
  dsimp [v,u] at *
  linarith [mul_le_mul_of_nonneg_left hp E.nonneg]

end Astra.Chain
