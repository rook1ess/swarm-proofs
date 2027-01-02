module
public import Visibility.RatePair

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

/-!
A path followed by one interior message and the same path backwards. Its
bilinear form is a positive sum of squares, so the paired entropy controls
all products of two deviations between the rows of the path.
-/
namespace Rate
open MeasureTheory Real ReplicaMetric Walk Leaf
variable {L : Type*} [Fintype L] (M : SBM L) {d b r : ℝ} {D : Dual L} {m : ℕ}
  (p : Children L m) (z : Msg L)

def mark (a : L) := value M p M.centre (vertex a)
def load (a : L) := z.val a*mark M p a
def girth := ∑ a, load M p z a*weight M p (vertex a)
def square := ∑ a, load M p z a*mark M p a
def base (l : L) := (∑ a, load M p z a*Walk.entry M p l a)/girth M p z
def unit (a : L) := mark M p a*girth M p z/square M p z
def shift (a l : L) := Walk.entry M p l a/unit M p z a-base M p z l
def share (a : L) := load M p z a*mark M p a/square M p z
def bulk := girth M p z^2/square M p z

theorem mark_pos (a : L) : 0 < mark M p a := value_pos M _ _ _

theorem load_nonneg (a : L) : 0 ≤ load M p z a := mul_nonneg (z.property.1 a) (mark_pos M p a).le

theorem girth_pos : 0 < girth M p z := by
  obtain ⟨a,ha⟩ := SBM.some_pos z
  exact Finset.sum_pos' (fun a _ => mul_nonneg (load_nonneg M p z a) (weight_pos M p _).le)
    ⟨a,Finset.mem_univ _,mul_pos (mul_pos ha (mark_pos M p a)) (weight_pos M p _)⟩

theorem square_pos : 0 < square M p z := by
  obtain ⟨a,ha⟩ := SBM.some_pos z
  exact Finset.sum_pos' (fun a _ => mul_nonneg (load_nonneg M p z a) (mark_pos M p a).le)
    ⟨a,Finset.mem_univ _,mul_pos (mul_pos ha (mark_pos M p a)) (mark_pos M p a)⟩

theorem unit_pos (a : L) : 0 < unit M p z a :=
  div_pos (mul_pos (mark_pos M p a) (girth_pos M p z)) (square_pos M p z)

theorem bulk_pos : 0 < bulk M p z := div_pos (pow_pos (girth_pos M p z) 2) (square_pos M p z)

theorem share_nonneg (a : L) : 0 ≤ share M p z a :=
  div_nonneg (mul_nonneg (load_nonneg M p z a) (mark_pos M p a).le) (square_pos M p z).le

theorem share_sum : ∑ a, share M p z a = 1 := by
  unfold share
  rw [← Finset.sum_div]
  exact div_self (square_pos M p z).ne'

theorem entry_field (l a : L) :
    Walk.entry M p l a = weight M p (vertex a)*M.field l (send M p (vertex a)) :=
  row_field M p (vertex a) l

theorem base_box (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) : Box d b (base M p z) := by
  intro l
  have hp := girth_pos M p z
  have hf (a : L) : M.field l (send M p (vertex a)) ∈ Set.Icc d b := range_mean (hw l) _
  have hn (a : L) : 0 ≤ load M p z a*weight M p (vertex a) :=
    mul_nonneg (load_nonneg M p z a) (weight_pos M p _).le
  constructor
  · rw [base,le_div_iff₀ hp,girth,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [entry_field]
    have h := mul_le_mul_of_nonneg_left (hf a).1 (hn a)
    linarith only [h]
  · rw [base,div_le_iff₀ hp,girth,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [entry_field]
    have h := mul_le_mul_of_nonneg_left (hf a).2 (hn a)
    linarith only [h]

theorem column_linear (u : Msg L) (a : L) :
    value M p u (vertex a) = linearTest (fun l => Walk.entry M p l a) u :=
  (mix_row M p (vertex a) u).symm.trans (mix_eq _ _)

theorem share_entry (l a : L) :
    share M p z a*(Walk.entry M p l a/unit M p z a) = load M p z a*Walk.entry M p l a/girth M p z := by
  have h₁ := (mark_pos M p a).ne'
  have h₂ := (girth_pos M p z).ne'
  have h₃ := (square_pos M p z).ne'
  unfold share unit
  field_simp

theorem base_mean (l : L) :
    base M p z l = ∑ a, share M p z a*(Walk.entry M p l a/unit M p z a) := by
  simp only [share_entry]
  rw [← Finset.sum_div]
  rfl

theorem row_unit (a : L) :
    base M p z+shift M p z a = fun l => Walk.entry M p l a/unit M p z a := by
  funext l
  rw [Pi.add_apply,shift]
  ring

theorem linear_div (g : L → ℝ) (c : ℝ) (u : Msg L) :
    linearTest (fun l => g l/c) u = linearTest g u/c := by
  unfold linearTest
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => div_mul_eq_mul_div _ _ _

theorem unit_linear (a : L) (u : Msg L) :
    linearTest (base M p z+shift M p z a) u = value M p u (vertex a)/unit M p z a := by
  rw [row_unit,linear_div,column_linear]

theorem value_unit (a : L) (u : Msg L) :
    value M p u (vertex a) = unit M p z a*linearTest (base M p z+shift M p z a) u := by
  rw [unit_linear,mul_div_cancel₀ _ (unit_pos M p z a).ne']

theorem linear_sum (w : L → ℝ) (e : L → L → ℝ) (u : Msg L) :
    linearTest (fun l => ∑ a, w a*e a l) u = ∑ a, w a*linearTest (e a) u := by
  unfold linearTest
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => mul_assoc _ _ _

theorem base_linear (u : Msg L) :
    linearTest (base M p z) u =
      ∑ a, share M p z a*(value M p u (vertex a)/unit M p z a) := by
  have he : base M p z = fun l => ∑ a, share M p z a*(Walk.entry M p l a/unit M p z a) :=
    funext (base_mean M p z)
  rw [he,linear_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [linear_div,column_linear]

theorem shift_linear (a : L) (u : Msg L) :
    linearTest (shift M p z a) u =
      value M p u (vertex a)/unit M p z a-linearTest (base M p z) u := by
  have h := unit_linear M p z a u
  rw [linear_add] at h
  linarith only [h]

theorem covariance_sum {q : L → ℝ} (hq : ∑ a, q a = 1) (x y : L → ℝ) :
    (∑ a, q a*x a)*(∑ a, q a*y a)+
      ∑ a, q a*((x a-∑ c, q c*x c)*(y a-∑ c, q c*y c)) = ∑ a, q a*(x a*y a) := by
  set X := ∑ c, q c*x c with hX
  set Y := ∑ c, q c*y c with hY
  have h (a : L) : q a*((x a-X)*(y a-Y)) =
      q a*(x a*y a)-Y*(q a*x a)-X*(q a*y a)+X*Y*q a := by ring
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hq,← hX,← hY]
  ring

theorem share_unit (a : L) (x y : ℝ) :
    bulk M p z*(share M p z a*(x/unit M p z a*(y/unit M p z a))) = z.val a*x*y := by
  have h₁ := (mark_pos M p a).ne'
  have h₂ := (girth_pos M p z).ne'
  have h₃ := (square_pos M p z).ne'
  unfold bulk share unit load
  field_simp

theorem palindrome_value (u v : Msg L) :
    value M (join p z p) u v =
      bulk M p z*crossForm (base M p z) (share M p z) (shift M p z) (u,v) := by
  have he := covariance_sum (share_sum M p z)
    (fun a => value M p u (vertex a)/unit M p z a) (fun a => value M p v (vertex a)/unit M p z a)
  rw [value_join]
  change _ = bulk M p z*(linearTest (base M p z) u*linearTest (base M p z) v+
    ∑ a, share M p z a*(linearTest (shift M p z a) u*linearTest (shift M p z a) v))
  simp only [shift_linear,base_linear]
  rw [he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (share_unit M p z a _ _).symm

theorem cross_tensor (g q : L → ℝ) (θ : L → L → ℝ) :
    (⟨crossForm g q θ,cross_cont g q θ⟩ : PairTest L) =
      tensor (price g) (price g)+∑ a, q a • tensor (price (θ a)) (price (θ a)) := by
  ext ⟨u,v⟩
  rw [ContinuousMap.add_apply,ContinuousMap.sum_apply]
  rfl

theorem palindrome_pair (hk : Kills D) :
    pair D D (pathEntropy M (join p z p)) =
      bulk M p z*pair D D (crossEntropy (base M p z) (share M p z) (shift M p z)) := by
  let X : PairTest L := ⟨_,cross_cont (base M p z) (share M p z) (shift M p z)⟩
  have hp := bulk_pos M p z
  have he : pathEntropy M (join p z p) =
      bulk M p z • crossEntropy (base M p z) (share M p z) (shift M p z)+
        (bulk M p z*log (bulk M p z)) • X+(1-bulk M p z) • (1:PairTest L) := by
    ext ⟨u,v⟩
    have hv := value_pos M (join p z p) u v
    rw [palindrome_value] at hv
    have hx := pos_of_mul_pos_right hv hp.le
    change Λ (value M (join p z p) u v) = bulk M p z*Λ (crossForm _ _ _ (u,v))+
      bulk M p z*log (bulk M p z)*crossForm _ _ _ (u,v)+(1-bulk M p z)*1
    rw [palindrome_value,lam_scale hp hx,mul_one]
  have hX : pair D D X = 0 := by
    change pair D D (⟨crossForm _ _ _,cross_cont _ _ _⟩ : PairTest L) = 0
    rw [cross_tensor]
    simp only [map_add,map_sum,map_smul,pair_tensor,hk.price,mul_zero,smul_zero,
      Finset.sum_const_zero,add_zero]
  rw [he,map_add,map_add,map_smul,map_smul,map_smul,hX,pair_one hk]
  simp only [smul_eq_mul,mul_zero,add_zero]

/-! Size of the deviations. -/

def spread (d b : ℝ) := b/d*(sizeFactor L d b^2*√(sumEnergy M p/total M p))

theorem spread_nonneg (hd : 0 < d) (hb : d ≤ b) : 0 ≤ spread M p d b := by
  have := hd.trans_le hb
  unfold spread
  positivity

theorem mark_ratio (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (l a c : L) :
    |Walk.entry M p l a/mark M p a-Walk.entry M p l c/mark M p c| ≤
      sizeFactor L d b^2*√(sumEnergy M p/total M p) := by
  have h₁ := mark_pos M p a
  have h₂ := mark_pos M p c
  have ht := total_pos M p
  have hs := sizeFactor_nonneg L d b
  have hx : (Walk.entry M p l a*mark M p c-Walk.entry M p l c*mark M p a)^2 ≤
      sumEnergy M p*total M p^3 := cross_square M p M.centre (vertex a) (vertex c) l
  have hm (a : L) : total M p ≤ sizeFactor L d b*mark M p a :=
    total_bound M hd hw p M.centre (vertex a)
  have he : Walk.entry M p l a/mark M p a-Walk.entry M p l c/mark M p c =
      (Walk.entry M p l a*mark M p c-Walk.entry M p l c*mark M p a)/(mark M p a*mark M p c) := by
    field_simp
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [he,div_pow,mul_pow (sizeFactor L d b^2),
    sq_sqrt (div_nonneg (sumEnergy_nonneg M p) ht.le),
    div_le_iff₀ (by positivity)]
  apply hx.trans
  have hq : total M p^2 ≤ sizeFactor L d b^2*(mark M p a*mark M p c) := by
    calc
      _ = total M p*total M p := sq _
      _ ≤ (sizeFactor L d b*mark M p a)*(sizeFactor L d b*mark M p c) :=
        mul_le_mul (hm a) (hm c) ht.le (ht.le.trans (hm a))
      _ = _ := by ring
  have hq' := pow_le_pow_left₀ (sq_nonneg (total M p)) hq 2
  calc
    _ = sumEnergy M p/total M p*(total M p^2)^2 := by field_simp
    _ ≤ sumEnergy M p/total M p*(sizeFactor L d b^2*(mark M p a*mark M p c))^2 :=
      mul_le_mul_of_nonneg_left hq' (div_nonneg (sumEnergy_nonneg M p) ht.le)
    _ = _ := by ring

theorem base_centre : linearTest (base M p z) M.centre = square M p z/girth M p z := by
  rw [base_linear]
  have h (a : L) : share M p z a*(value M p M.centre (vertex a)/unit M p z a) =
      load M p z a*mark M p a/girth M p z := by
    have h₁ := (mark_pos M p a).ne'
    have h₂ := (girth_pos M p z).ne'
    have h₃ := (square_pos M p z).ne'
    change load M p z a*mark M p a/square M p z*
      (mark M p a/(mark M p a*girth M p z/square M p z)) = _
    field_simp
  simp only [h]
  rw [← Finset.sum_div]
  rfl

theorem shift_near (hd : 0 < d) (hb : d ≤ b) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (a : L) :
    Near (spread M p d b) (base M p z) (shift M p z a) := by
  intro l
  have hg := base_box M p z hw
  have hb' := hd.trans_le hb
  let c := linearTest (base M p z) M.centre
  let A := sizeFactor L d b^2*√(sumEnergy M p/total M p)
  have hA : 0 ≤ A := by unfold A;positivity
  have hc : c ∈ Set.Icc d b := range_mean hg _
  have he : shift M p z a l =
      ∑ e, share M p z e*(c*(Walk.entry M p l a/mark M p a-Walk.entry M p l e/mark M p e)) := by
    have h (e : L) : share M p z e*(c*(Walk.entry M p l a/mark M p a-Walk.entry M p l e/mark M p e)) =
        share M p z e*(Walk.entry M p l a/unit M p z a)-share M p z e*(Walk.entry M p l e/unit M p z e) := by
      have h₁ := (mark_pos M p a).ne'
      have h₂ := (girth_pos M p z).ne'
      have h₃ := (square_pos M p z).ne'
      have h₄ := (mark_pos M p e).ne'
      unfold c
      rw [base_centre,← mul_sub]
      congr 1
      unfold unit
      field_simp
    simp only [h,Finset.sum_sub_distrib,← Finset.sum_mul,share_sum,one_mul,← base_mean]
    rfl
  have h₁ : |shift M p z a l| ≤ c*A := by
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h (e : L) : |share M p z e*(c*(Walk.entry M p l a/mark M p a-Walk.entry M p l e/mark M p e))| ≤
        share M p z e*(c*A) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (share_nonneg M p z e),abs_of_nonneg (hd.le.trans hc.1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mark_ratio M p hd hw l a e)
        (hd.le.trans hc.1)) (share_nonneg M p z e)
    apply (Finset.sum_le_sum fun e _ => h e).trans_eq
    rw [← Finset.sum_mul,share_sum,one_mul]
  apply h₁.trans
  have h₂ : c ≤ b/d*base M p z l := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    exact mul_le_mul hc.2 (hg l).1 hd.le hb'.le
  calc
    _ ≤ b/d*base M p z l*A := mul_le_mul_of_nonneg_right h₂ hA
    _ = _ := by unfold spread A;ring

theorem unit_le (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (a : L) :
    unit M p z a ≤ total M p/d := by
  have h₁ := girth_pos M p z
  have h₂ := square_pos M p z
  have hc : d ≤ square M p z/girth M p z := by
    rw [← base_centre]
    exact (range_mean (base_box M p z hw) _).1
  have hm : mark M p a ≤ total M p := column_le M p a M.centre
  rw [le_div_iff₀ h₁] at hc
  rw [unit,div_le_div_iff₀ h₂ hd]
  calc
    _ = mark M p a*(d*girth M p z) := by ring
    _ ≤ _ := mul_le_mul hm hc (by positivity) (total_pos M p).le

theorem share_lower (hd : 0 < d) (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (a : L) :
    z.val a*(d/b)^2 ≤ share M p z a := by
  obtain ⟨i,_⟩ := SBM.some_pos z
  have hb := hd.trans_le ((hw i i).1.trans (hw i i).2)
  have hs := square_pos M p z
  have hm (c : L) : mark M p c ≤ b/d*mark M p a :=
    right_bound M hd hw p M.centre (vertex c) (vertex a)
  have hq : square M p z ≤ (b/d*mark M p a)^2 := by
    calc
      _ ≤ ∑ c, z.val c*(b/d*mark M p a)^2 := by
        apply Finset.sum_le_sum
        intro c _
        rw [load,mul_assoc,← sq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mark_pos M p c).le (hm c) 2)
          (z.property.1 c)
      _ = _ := by rw [← Finset.sum_mul,z.property.2,one_mul]
  rw [share,le_div_iff₀ hs,load,mul_assoc (z.val a),mul_assoc (z.val a)]
  apply mul_le_mul_of_nonneg_left _ (z.property.1 a)
  calc
    _ ≤ (d/b)^2*(b/d*mark M p a)^2 := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = _ := by field_simp

/-! The Jensen difference of the path entropies. -/

def defect (v : Msg L) : C(Msg L,ℝ) :=
  (∑ a, v.val a • slice (pathEntropy M p) (vertex a))-slice (pathEntropy M p) v

theorem kills_scale (hk : Kills D) {c : ℝ} (hc : 0 < c) {y : L → ℝ}
    (hy : ∀ u : Msg L, 0 < linearTest y u) {f : C(Msg L,ℝ)}
    (hf : ∀ u, f u = Λ (c*linearTest y u)) : D f = c*D (lam y) := by
  have he : f = c • lam y+(c*log c) • price y+(1-c) • (1:C(Msg L,ℝ)) := by
    ext u
    rw [hf u,lam_scale hc (hy u)]
    change _ = c*Λ (linearTest y u)+c*log c*linearTest y u+(1-c)*1
    rw [mul_one]
  rw [he,map_add,map_add,map_smul,map_smul,map_smul,hk.price,hk.one,smul_zero,smul_zero,
    add_zero,add_zero,smul_eq_mul]

theorem formk_mix (hd : 0 < d) {g : L → ℝ} (hg : Box d b g) (w : L → ℝ) (e : L → L → ℝ)
    (k : ℕ) : formk hd g (fun _ : Fin k => fun l => ∑ a, w a*e a l) =
      ∑ J : Fin k → L, (∏ i, w (J i)) • formk hd g fun i => e (J i) := by
  ext u
  have hs : ReplicaMetric.score hd g (fun l => ∑ a, w a*e a l) u =
      ∑ a, w a*ReplicaMetric.score hd g (e a) u := by
    simp only [score_value hd hg]
    rw [linear_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => mul_div_assoc _ _ _
  simp only [formk,ContinuousMap.mul_apply,ContinuousMap.prod_apply,ContinuousMap.sum_apply,hs]
  rw [Fintype.prod_sum (fun _ : Fin k => fun a => w a*ReplicaMetric.score hd g (e a) u),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.prod_mul_distrib,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.mul_apply,
    ContinuousMap.prod_apply]
  ring

theorem near_mix {ρ : ℝ} {g w : L → ℝ} {e : L → L → ℝ} (hw : ∀ a, 0 ≤ w a) (hw' : ∑ a, w a = 1)
    (he : ∀ a, Near ρ g (e a)) : Near ρ g (fun l => ∑ a, w a*e a l) := by
  intro l
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h (a : L) : |w a*e a l| ≤ w a*(ρ*g l) := by
    rw [abs_mul,abs_of_nonneg (hw a)]
    exact mul_le_mul_of_nonneg_left (he a l) (hw a)
  apply (Finset.sum_le_sum fun a _ => h a).trans_eq
  rw [← Finset.sum_mul,hw',one_mul]

theorem lam_split (hd : 0 < d) {ρ : ℝ} {g h : L → ℝ} (hg : Box d b g) (hρ : ρ < 1)
    (hn : Near ρ g h) :
    D (lam (g+h)) = D (lam g)+D (price h*logBase g (base_pos hd hg))+D (rest hd g h) := by
  rw [lam_near hd hg hρ hn,map_add,map_add]
  rfl

/-- The quadratic part of each deviation is controlled by the palindrome. -/
theorem shift_square (hk : Kills D) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) {ζ : ℝ} (hζ : 0 < ζ) (hz : ∀ a, ζ ≤ z.val a)
    (hs : spread M p d b*r ≤ 1/2) (hN : radius D hd b r ≤ 1) (J : Fin 2 → L) :
    |D (formk hd (base M p z) fun i => shift M p z (J i))| ≤
      √(2*(|pair D D (pathEntropy M (join p z p))|/bulk M p z+2*(spread M p d b*r)^6))/
        (ζ*(d/b)^2) := by
  have hb' := hd.trans_le hb
  let x := spread M p d b*r
  let E := |pair D D (pathEntropy M (join p z p))|/bulk M p z
  have hρ := spread_nonneg M p hd hb
  have hx : 0 ≤ x := mul_nonneg hρ (zero_le_one.trans hr)
  have hE : 0 ≤ E := div_nonneg (abs_nonneg _) (bulk_pos M p z).le
  have hR := radius_nonneg D hd hb hr
  have hc : 0 < ζ*(d/b)^2 := by positivity
  have h := second_order hk hd hb hr (base_box M p z hw) hρ (hs.trans_lt (by norm_num))
    (share_nonneg M p z) (share_sum M p z).le (shift_near M p z hd hb hw) J
  have he : |pair D D (crossEntropy (base M p z) (share M p z) (shift M p z))| = E := by
    unfold E
    rw [palindrome_pair M p z hk,abs_mul,abs_of_pos (bulk_pos M p z),
      mul_div_cancel_left₀ _ (bulk_pos M p z).ne']
  have ht : ((spread M p d b*r)^2)^3*radius D hd b r^2/(1-(spread M p d b*r)^2) ≤ 2*x^6 := by
    have hx₂ : x^2 ≤ 1/2 := by
      have := pow_le_pow_left₀ hx hs 2
      linarith only [this]
    have hq : radius D hd b r^2 ≤ 1 := pow_le_one₀ hR hN
    change (x^2)^3*radius D hd b r^2/(1-x^2) ≤ _
    rw [div_le_iff₀ (by linarith only [hx₂])]
    have h₁ : (x^2)^3*radius D hd b r^2 ≤ x^6 := by
      rw [← pow_mul]
      exact mul_le_of_le_one_right (by positivity) hq
    have h₂ : x^6 ≤ 2*x^6*(1-x^2) := by
      have : 0 ≤ x^6*(1-2*x^2) := mul_nonneg (by positivity) (by linarith only [hx₂])
      linarith only [this]
    exact h₁.trans h₂
  rw [he] at h
  have hl : (ζ*(d/b)^2)^2 ≤ ∏ i, share M p z (J i) := by
    rw [Fin.prod_univ_two,sq]
    have hh (a : L) : ζ*(d/b)^2 ≤ share M p z a :=
      (mul_le_mul_of_nonneg_right (hz a) (sq_nonneg _)).trans (share_lower M p z hd hw a)
    exact mul_le_mul (hh _) (hh _) hc.le (hc.le.trans (hh _))
  let X := D (formk hd (base M p z) fun i => shift M p z (J i))
  have hX : (X*(ζ*(d/b)^2))^2 ≤ 2*(E+2*x^6) := by
    rw [mul_pow,mul_comm]
    exact (mul_le_mul_of_nonneg_right hl (sq_nonneg X)).trans
      (h.trans (by linarith only [ht]))
  have hh := abs_le_sqrt hX
  rw [abs_mul,abs_of_pos hc] at hh
  rw [le_div_iff₀ hc]
  exact hh

theorem rest_le (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) {ρ Q : ℝ} {g h : L → ℝ}
    (hg : Box d b g) (hρ : 0 ≤ ρ) (hs : ρ*r ≤ 1/2) (hN : radius D hd b r ≤ 1) (hn : Near ρ g h)
    (hQ : |D (formk hd g (fun _ : Fin 2 => h))| ≤ Q) :
    |D (rest hd g h)| ≤ Q/2+2*(ρ*r)^3 := by
  have hx : 0 ≤ ρ*r := mul_nonneg hρ (zero_le_one.trans hr)
  have hh := rest_bound (D := D) hd hb hr hg hρ (hs.trans_lt (by norm_num)) hn
  have hc : cubicTail r ρ (radius D hd b r) ≤ 2*(ρ*r)^3 := by
    unfold cubicTail
    rw [div_le_iff₀ (by linarith only [hs])]
    have h₁ : (ρ*r)^3*radius D hd b r ≤ (ρ*r)^3 := mul_le_of_le_one_right (by positivity) hN
    have h₂ : 0 ≤ (ρ*r)^3*(1-2*(ρ*r)) := mul_nonneg (by positivity) (by linarith only [hs])
    linarith only [h₁,h₂]
  have h₁ := abs_le.mp (hh.trans hc)
  have h₂ := abs_le.mp hQ
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem defect_split (hk : Kills D) (hd : 0 < d) (hb : d ≤ b)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) (hs : spread M p d b < 1) (v : Msg L) :
    let σ := ∑ a, v.val a*unit M p z a
    let w := fun a => v.val a*unit M p z a/σ
    0 < σ ∧ (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      D (defect M p v) = σ*(∑ a, w a*D (rest hd (base M p z) (shift M p z a))-
        D (rest hd (base M p z) (fun l => ∑ a, w a*shift M p z a l))) := by
  intro σ w
  have hg := base_box M p z hw
  have hρ := spread_nonneg M p hd hb
  have hσ : 0 < σ := by
    obtain ⟨a,ha⟩ := SBM.some_pos v
    exact Finset.sum_pos' (fun a _ => mul_nonneg (v.property.1 a) (unit_pos M p z a).le)
      ⟨a,Finset.mem_univ _,mul_pos ha (unit_pos M p z a)⟩
  have hw₀ (a : L) : 0 ≤ w a :=
    div_nonneg (mul_nonneg (v.property.1 a) (unit_pos M p z a).le) hσ.le
  have hw₁ : ∑ a, w a = 1 := by
    unfold w
    rw [← Finset.sum_div]
    exact div_self hσ.ne'
  have hn := shift_near M p z hd hb hw
  let g := base M p z
  let e := fun l => ∑ a, w a*shift M p z a l
  have hm : Near (spread M p d b) g e := near_mix hw₀ hw₁ hn
  have hp {h : L → ℝ} (hh : Near (spread M p d b) g h) (u : Msg L) :
      0 < linearTest (g+h) u := by
    have h₁ := base_pos hd hg u
    have h₂ := (abs_le.mp (near_linear hh u)).1
    have h₃ : spread M p d b*linearTest g u < linearTest g u := mul_lt_of_lt_one_left h₁ hs
    rw [linear_add]
    linarith only [h₂,h₃]
  have h₁ (a : L) : D (slice (pathEntropy M p) (vertex a)) =
      unit M p z a*(D (lam g)+D (price (shift M p z a)*logBase g (base_pos hd hg))+
        D (rest hd g (shift M p z a))) := by
    rw [← lam_split hd hg hs (hn a)]
    apply kills_scale hk (unit_pos M p z a) (hp (hn a))
    intro u
    change Λ (value M p u (vertex a)) = _
    rw [value_unit M p z]
  have h₂ : D (slice (pathEntropy M p) v) =
      σ*(D (lam g)+D (price e*logBase g (base_pos hd hg))+D (rest hd g e)) := by
    rw [← lam_split hd hg hs hm]
    apply kills_scale hk hσ (hp hm)
    intro u
    change Λ (value M p u v) = _
    congr 1
    rw [← column_mix M p u v,Walk.mix,linear_add,linear_sum]
    have h (a : L) : v.val a*value M p u (vertex a) =
        σ*(w a*linearTest g u+w a*linearTest (shift M p z a) u) := by
      rw [value_unit M p z,linear_add]
      unfold w g
      field_simp
    simp only [h]
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,hw₁,one_mul]
  have h₃ : D (price e*logBase g (base_pos hd hg)) =
      ∑ a, w a*D (price (shift M p z a)*logBase g (base_pos hd hg)) := by
    have he : price e*logBase g (base_pos hd hg) =
        ∑ a, w a • (price (shift M p z a)*logBase g (base_pos hd hg)) := by
      ext u
      rw [ContinuousMap.mul_apply,ContinuousMap.sum_apply]
      change linearTest e u*log (linearTest g u) =
        ∑ a, w a*(linearTest (shift M p z a) u*log (linearTest g u))
      rw [linear_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
    rw [he,map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul,smul_eq_mul]
  refine ⟨hσ,hw₀,hw₁,?_⟩
  have h₄ (a : L) : v.val a*(unit M p z a*(D (lam g)+
      D (price (shift M p z a)*logBase g (base_pos hd hg))+D (rest hd g (shift M p z a)))) =
      σ*(w a*D (lam g)+w a*D (price (shift M p z a)*logBase g (base_pos hd hg))+
        w a*D (rest hd g (shift M p z a))) := by
    unfold w
    field_simp
  rw [defect,map_sub,map_sum]
  simp only [map_smul,smul_eq_mul,h₁,h₄]
  rw [h₂,h₃,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    hw₁]
  ring

/-- The bound used in the iteration: third order in the size of the
deviations, plus the paired entropy of the palindrome. -/
theorem defect_bound (hk : Kills D) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r)
    (hw : ∀ i j, M.kernel i j ∈ Set.Icc d b) {ζ : ℝ} (hζ : 0 < ζ) (hz : ∀ a, ζ ≤ z.val a)
    (hs : spread M p d b*r ≤ 1/2) (hN : radius D hd b r ≤ 1) (v : Msg L) :
    |D (defect M p v)| ≤ total M p/d*
      (√(2*(|pair D D (pathEntropy M (join p z p))|/bulk M p z+2*(spread M p d b*r)^6))/
        (ζ*(d/b)^2)+4*(spread M p d b*r)^3) := by
  have hρ := spread_nonneg M p hd hb
  have hs₁ : spread M p d b < 1 :=
    (le_mul_of_one_le_right hρ hr).trans_lt (hs.trans_lt (by norm_num))
  obtain ⟨hσ,hw₀,hw₁,he⟩ := defect_split M p z hk hd hb hw hs₁ v
  set σ := ∑ a, v.val a*unit M p z a with hσ'
  set w := fun a => v.val a*unit M p z a/σ with hw'
  set Q := √(2*(|pair D D (pathEntropy M (join p z p))|/bulk M p z+
    2*(spread M p d b*r)^6))/(ζ*(d/b)^2) with hQ'
  have hg := base_box M p z hw
  have hn := shift_near M p z hd hb hw
  have hQ (J : Fin 2 → L) := shift_square M p z hk hd hb hr hw hζ hz hs hN J
  have hx : 0 ≤ spread M p d b*r := mul_nonneg hρ (zero_le_one.trans hr)
  have hT : 0 ≤ Q/2+2*(spread M p d b*r)^3 := by
    have : 0 ≤ Q := by rw [hQ'];positivity
    positivity
  have h₁ (a : L) : |D (rest hd (base M p z) (shift M p z a))| ≤
      Q/2+2*(spread M p d b*r)^3 :=
    rest_le hd hb hr hg hρ hs hN (hn a) (hQ fun _ => a)
  have h₂ : |D (rest hd (base M p z) (fun l => ∑ a, w a*shift M p z a l))| ≤
      Q/2+2*(spread M p d b*r)^3 := by
    apply rest_le hd hb hr hg hρ hs hN (near_mix hw₀ hw₁ hn)
    rw [formk_mix hd hg,map_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h (J : Fin 2 → L) : |D ((∏ i, w (J i)) • formk hd (base M p z) fun i => shift M p z (J i))| ≤
        (∏ i, w (J i))*Q := by
      rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (Finset.prod_nonneg fun i _ => hw₀ _)]
      exact mul_le_mul_of_nonneg_left (hQ J) (Finset.prod_nonneg fun i _ => hw₀ _)
    apply (Finset.sum_le_sum fun J _ => h J).trans_eq
    have hh : ∑ J : Fin 2 → L, ∏ i, w (J i) = (∑ a, w a)^2 := by
      rw [← Fintype.prod_sum (fun _ : Fin 2 => w),Finset.prod_const,Finset.card_univ,
        Fintype.card_fin]
    rw [← Finset.sum_mul,hh,hw₁,one_pow,one_mul]
  have h₃ : |∑ a, w a*D (rest hd (base M p z) (shift M p z a))| ≤
      Q/2+2*(spread M p d b*r)^3 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h (a : L) : |w a*D (rest hd (base M p z) (shift M p z a))| ≤
        w a*(Q/2+2*(spread M p d b*r)^3) := by
      rw [abs_mul,abs_of_nonneg (hw₀ a)]
      exact mul_le_mul_of_nonneg_left (h₁ a) (hw₀ a)
    apply (Finset.sum_le_sum fun a _ => h a).trans_eq
    rw [← Finset.sum_mul,hw₁,one_mul]
  have hσ₁ : σ ≤ total M p/d := by
    calc
      _ ≤ ∑ a, v.val a*(total M p/d) := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (unit_le M p z hd hw a) (v.property.1 a)
      _ = _ := by rw [← Finset.sum_mul,v.property.2,one_mul]
  rw [he,abs_mul,abs_of_pos hσ]
  apply mul_le_mul hσ₁ _ (abs_nonneg _) (div_nonneg (total_pos M p).le hd.le)
  apply (abs_sub _ _).trans
  linarith only [h₂,h₃]

end Rate
end Visibility
