module
public import Visibility.RateExpand

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Rate
open MeasureTheory Real ReplicaMetric
variable {L : Type*} [Fintype L] {d b r ρ : ℝ} {D : Dual L} {k : ℕ} {g : L → ℝ}
  {p : L → ℝ} {θ : L → L → ℝ}

/-- A rank-one form with a symmetric correction. -/
def crossForm (g p : L → ℝ) (θ : L → L → ℝ) (z : Msg L × Msg L) :=
  linearTest g z.1*linearTest g z.2+∑ a, p a*(linearTest (θ a) z.1*linearTest (θ a) z.2)

theorem cross_cont (g p : L → ℝ) (θ : L → L → ℝ) : Continuous (crossForm g p θ) :=
  (((linear_cont g).comp continuous_fst).mul ((linear_cont g).comp continuous_snd)).add
    (continuous_finsetSum _ fun a _ => continuous_const.mul
      (((linear_cont (θ a)).comp continuous_fst).mul ((linear_cont (θ a)).comp continuous_snd)))

def crossEntropy (g p : L → ℝ) (θ : L → L → ℝ) : PairTest L :=
  ⟨fun z => Λ (crossForm g p θ z),
    ((continuous_mul_log.comp (cross_cont g p θ)).sub (cross_cont g p θ)).add continuous_const⟩

def crossRatio (hd : 0 < d) (g p : L → ℝ) (θ : L → L → ℝ) : PairTest L :=
  ∑ a, p a • tensor (score hd g (θ a)) (score hd g (θ a))

theorem ratio_value (hd : 0 < d) (g p : L → ℝ) (θ : L → L → ℝ) (u v : Msg L) :
    crossRatio hd g p θ (u,v) = ∑ a, p a*(score hd g (θ a) u*score hd g (θ a) v) := by
  rw [crossRatio,ContinuousMap.sum_apply]
  rfl

theorem ratio_small (hd : 0 < d) (hg : Box d b g) (hρ : 0 ≤ ρ) (hp : ∀ a, 0 ≤ p a)
    (hp' : ∑ a, p a ≤ 1) (hθ : ∀ a, Near ρ g (θ a)) (z : Msg L × Msg L) :
    |crossRatio hd g p θ z| ≤ ρ^2 := by
  obtain ⟨u,v⟩ := z
  rw [ratio_value]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h (a : L) : |p a*(score hd g (θ a) u*score hd g (θ a) v)| ≤ p a*ρ^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (hp a),sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (score_small hd hg (hθ a) u)
      (score_small hd hg (hθ a) v) (abs_nonneg _) hρ) (hp a)
  apply (Finset.sum_le_sum fun a _ => h a).trans
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) hp'

def squares (D : Dual L) (hd : 0 < d) (g p : L → ℝ) (θ : L → L → ℝ) (k : ℕ) :=
  ∑ J : Fin k → L, (∏ i, p (J i))*(D (formk hd g fun i => θ (J i)))^2

theorem ratio_power (hd : 0 < d) (g p : L → ℝ) (θ : L → L → ℝ) (k : ℕ) :
    tensor (price g) (price g)*crossRatio hd g p θ^k =
      ∑ J : Fin k → L, (∏ i, p (J i)) •
        tensor (formk hd g fun i => θ (J i)) (formk hd g fun i => θ (J i)) := by
  ext ⟨u,v⟩
  have he : (∑ a, p a*(score hd g (θ a) u*score hd g (θ a) v))^k =
      ∑ J : Fin k → L, ∏ i, (p (J i)*(score hd g (θ (J i)) u*score hd g (θ (J i)) v)) := by
    rw [← Fintype.prod_sum (fun _ : Fin k => fun a => p a*(score hd g (θ a) u*score hd g (θ a) v)),
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [ContinuousMap.mul_apply,ContinuousMap.pow_apply,ratio_value,he,Finset.mul_sum,
    ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,ContinuousMap.smul_apply,smul_eq_mul]
  simp only [tensor,ContinuousMap.coe_mk,formk,ContinuousMap.mul_apply,ContinuousMap.prod_apply]
  ring

theorem pair_power (hd : 0 < d) (g p : L → ℝ) (θ : L → L → ℝ) (k : ℕ) :
    pair D D (tensor (price g) (price g)*crossRatio hd g p θ^k) = squares D hd g p θ k := by
  rw [ratio_power]
  simp only [map_sum,map_smul,smul_eq_mul,pair_tensor,← sq]
  rfl

theorem squares_nonneg (hd : 0 < d) (hp : ∀ a, 0 ≤ p a) (k : ℕ) :
    0 ≤ squares D hd g p θ k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hp _) (sq_nonneg _)

theorem squares_bound (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (hg : Box d b g) (hρ : 0 ≤ ρ)
    (hp : ∀ a, 0 ≤ p a) (hp' : ∑ a, p a ≤ 1) (hθ : ∀ a, Near ρ g (θ a)) (k : ℕ) :
    squares D hd g p θ k ≤ ((ρ*r)^2)^k*radius D hd b r^2 := by
  let c := ((ρ*r)^2)^k*radius D hd b r^2
  have hc : 0 ≤ c := by unfold c;positivity
  have h (J : Fin k → L) : (∏ i, p (J i))*(D (formk hd g fun i => θ (J i)))^2 ≤
      (∏ i, p (J i))*c := by
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => hp _)
    have hh := pow_le_pow_left₀ (abs_nonneg _)
      (formk_bound (D := D) hd hb hr hg hρ (fun i => hθ (J i))) 2
    rw [sq_abs] at hh
    apply hh.trans_eq
    unfold c
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm k 2]
  apply (Finset.sum_le_sum fun J _ => h J).trans
  rw [← Finset.sum_mul]
  apply mul_le_of_le_one_left hc
  have he : ∑ J : Fin k → L, ∏ i, p (J i) = (∑ a, p a)^k := by
    rw [← Fintype.prod_sum (fun _ : Fin k => p),Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [he]
  exact pow_le_one₀ (Finset.sum_nonneg fun a _ => hp a) hp'

/-- The part of the paired expansion that is affine in one of the variables. -/
def flatPart (hd : 0 < d) (hg : Box d b g) (p : L → ℝ) (θ : L → L → ℝ) : PairTest L :=
  let l := logBase g (base_pos hd hg)
  tensor (price g*l) (price g)+tensor (price g) (price g*l)+
    ∑ a, p a • (tensor (price (θ a)*l) (price (θ a))+tensor (price (θ a)) (price (θ a)*l))-
    tensor (price g) (price g)+tensor 1 1

theorem flat_killed (hk : Kills D) (hd : 0 < d) (hg : Box d b g) (p : L → ℝ) (θ : L → L → ℝ) :
    pair D D (flatPart hd hg p θ) = 0 := by
  simp only [flatPart,map_add,map_sub,map_sum,map_smul,pair_tensor,hk.price,hk.one,mul_zero,
    zero_mul,add_zero,smul_zero,Finset.sum_const_zero,sub_zero]

theorem cross_split (hd : 0 < d) (hg : Box d b g) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hp : ∀ a, 0 ≤ p a) (hp' : ∑ a, p a ≤ 1) (hθ : ∀ a, Near ρ g (θ a)) :
    crossEntropy g p θ = flatPart hd hg p θ+
      tensor (price g) (price g)*gainFn (-crossRatio hd g p θ) := by
  ext ⟨u,v⟩
  let q := linearTest g u
  let q' := linearTest g v
  let x := crossRatio hd g p θ (u,v)
  have hq : 0 < q := base_pos hd hg u
  have hq' : 0 < q' := base_pos hd hg v
  have hρ₂ : ρ^2 < 1 := pow_lt_one₀ hρ hρ' (by norm_num)
  have hx := (abs_le.mp (ratio_small hd hg hρ hp hp' hθ (u,v))).1
  have hx' : 0 < 1+x := by unfold x;linarith only [hx,hρ₂]
  have hm : q*q'*x = ∑ a, p a*(linearTest (θ a) u*linearTest (θ a) v) := by
    unfold x
    rw [ratio_value,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [score_value hd hg,score_value hd hg]
    change q*q'*(p a*(linearTest (θ a) u/q*(linearTest (θ a) v/q'))) = _
    field_simp
  have he : crossForm g p θ (u,v) = q*q'*(1+x) := by
    change q*q'+_ = _
    rw [← hm]
    ring
  have hl : log (q*q') = log q+log q' := log_mul hq.ne' hq'.ne'
  have hf : flatPart hd hg p θ (u,v) = q*q'*(1+x)*log (q*q')-q*q'+1 := by
    have hs : (∑ a, p a • (tensor (price (θ a)*logBase g (base_pos hd hg)) (price (θ a))+
        tensor (price (θ a)) (price (θ a)*logBase g (base_pos hd hg)))) (u,v) =
        q*q'*x*(log q+log q') := by
      rw [hm,ContinuousMap.sum_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      change p a*(linearTest (θ a) u*log q*linearTest (θ a) v+
        linearTest (θ a) u*(linearTest (θ a) v*log q')) = _
      ring
    simp only [flatPart,ContinuousMap.add_apply,ContinuousMap.sub_apply,hs]
    change q*log q*q'+q*(q'*log q')+q*q'*x*(log q+log q')-q*q'+1*1 = _
    rw [hl]
    ring
  change Λ (crossForm g p θ (u,v)) = flatPart hd hg p θ (u,v)+
    q*q'*((1-(-x))*log (1-(-x))+-x)
  rw [he,hf,split_entropy (mul_pos hq hq') hx',sub_neg_eq_add]
  ring

/-- The leading term is half a sum of squares. -/
theorem cross_expansion (hk : Kills D) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (hg : Box d b g)
    (hρ : 0 ≤ ρ) (hs : ρ*r < 1) (hp : ∀ a, 0 ≤ p a) (hp' : ∑ a, p a ≤ 1)
    (hθ : ∀ a, Near ρ g (θ a)) :
    |pair D D (crossEntropy g p θ)-1/2*squares D hd g p θ 2| ≤
      ((ρ*r)^2)^3*radius D hd b r^2/(1-(ρ*r)^2) := by
  have hr' := zero_lt_one.trans_le hr
  have hρ' : ρ < 1 := (le_mul_of_one_le_right hρ hr).trans_lt hs
  have hρ₂ : ρ^2 < 1 := pow_lt_one₀ hρ hρ' (by norm_num)
  have hs₂ : (ρ*r)^2 < 1 := pow_lt_one₀ (by positivity) hs (by norm_num)
  let T := tensor (price g) (price g)
  let X := crossRatio hd g p θ
  have h₀ := gain_sum (f := -X) (sq_nonneg ρ) hρ₂ (fun z => by
    rw [ContinuousMap.neg_apply,abs_neg]
    exact ratio_small hd hg hρ hp hp' hθ z)
  have h₁ := (h₀.mul_left T).map (pair D D) (pair D D).continuous
  have hv (n : ℕ) : pair D D (T*(-X)^(n+2)) = (-1)^(n+2)*squares D hd g p θ (n+2) := by
    have he : T*(-X)^(n+2) = ((-1:ℝ)^(n+2)) • (T*X^(n+2)) := by
      ext z
      simp only [ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.neg_apply,
        ContinuousMap.smul_apply,smul_eq_mul]
      rw [neg_pow]
      ring
    rw [he,map_smul,smul_eq_mul]
    exact congrArg _ (pair_power hd g p θ (n+2))
  have h₂ := first_term (C := ((ρ*r)^2)^3*radius D hd b r^2) (τ := (ρ*r)^2) h₁ (sq_nonneg _) hs₂ (by
    intro n
    have hh := squares_bound (D := D) hd hb hr hg hρ hp hp' hθ (n+3)
    have hn := squares_nonneg (D := D) (g := g) (θ := θ) hd hp (n+3)
    rw [Function.comp_apply,mul_smul_comm,map_smul,smul_eq_mul,abs_mul,
      abs_of_nonneg (by positivity)]
    have he : |pair D D (T*(-X)^(n+1+2))| = squares D hd g p θ (n+3) := by
      rw [hv,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact abs_of_nonneg hn
    rw [he]
    have hc : 1/((((n+1:ℕ):ℝ)+1)*(((n+1:ℕ):ℝ)+2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast
      have := Nat.cast_nonneg (α := ℝ) n
      nlinarith
    apply (mul_le_of_le_one_left hn hc).trans (hh.trans_eq _)
    rw [pow_add]
    ring)
  have he : ((pair D D) ∘ fun n : ℕ => T*((1/(((n:ℝ)+1)*(n+2))) • (-X)^(n+2))) 0 =
      1/2*squares D hd g p θ 2 := by
    rw [Function.comp_apply,mul_smul_comm,map_smul,smul_eq_mul,hv]
    norm_num
  rw [he] at h₂
  rw [cross_split hd hg hρ hρ' hp hp' hθ,map_add,flat_killed hk,zero_add]
  exact h₂

/-- Every second-order value is controlled by the paired entropy and a term of sixth order. -/
theorem second_order (hk : Kills D) (hd : 0 < d) (hb : d ≤ b) (hr : 1 ≤ r) (hg : Box d b g)
    (hρ : 0 ≤ ρ) (hs : ρ*r < 1) (hp : ∀ a, 0 ≤ p a) (hp' : ∑ a, p a ≤ 1)
    (hθ : ∀ a, Near ρ g (θ a)) (J : Fin 2 → L) :
    (∏ i, p (J i))*(D (formk hd g fun i => θ (J i)))^2 ≤
      2*(|pair D D (crossEntropy g p θ)|+
        ((ρ*r)^2)^3*radius D hd b r^2/(1-(ρ*r)^2)) := by
  have h := abs_le.mp (cross_expansion hk hd hb hr hg hρ hs hp hp' hθ)
  have h₁ : (∏ i, p (J i))*(D (formk hd g fun i => θ (J i)))^2 ≤ squares D hd g p θ 2 :=
    Finset.single_le_sum (f := fun J : Fin 2 → L =>
      (∏ i, p (J i))*(D (formk hd g fun i => θ (J i)))^2)
      (fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hp _) (sq_nonneg _))
      (Finset.mem_univ J)
  have h₂ := le_abs_self (pair D D (crossEntropy g p θ))
  linarith only [h.1,h₁,h₂]

end Rate
end Visibility
