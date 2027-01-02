module

public import Astra.ProbeMesh

@[expose] public section
noncomputable section
namespace Astra.Scheme
open Supply FiniteLaw

variable {L : Type} [Fintype L] [Nontrivial L] [DecidableEq L] {S : Sym L}
  {I : Type} [Fintype I] [Nonempty I] {d : I → Balanced L}
  {n m j : ℕ} [NeZero n] [NeZero m] {t ε : ℝ}

variable {M H : ℕ} [NeZero M] [NeZero H]

omit [NeZero M] [NeZero H] in
theorem table_expect (u : Action L M H) (p : FiniteLaw (Code L M))
    (hp : ∀ b, portion u.val b * volume b ≤ p.weight b) {B : ℝ}
    {f : Msg L → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) B) :
    |p.expect (fun b => f (decode b))-(tableLaw u).expect (fun i => f (tablePoint i))| ≤
      (∑ a, missing u.val a)*B := by
  let g b := p.weight b-portion u.val b*volume b
  have hh : ∑ b, g b = ∑ a, missing u.val a := by
    unfold g; rw [Finset.sum_sub_distrib,p.total,missing_sum]
  have hl : 0 ≤ ∑ b, g b*f (decode b) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (sub_nonneg.mpr (hp b)) (hf _).1
  have hu : (∑ b, g b*f (decode b)) ≤ (∑ a, missing u.val a)*B := by
    rw [← hh,Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hf _).2 (sub_nonneg.mpr (hp b))
  have h₁ : 0 ≤ ∑ a, missing u.val a*f (vertex a) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (u.property a) (hf _).1
  have h₂ : (∑ a, missing u.val a*f (vertex a)) ≤ (∑ a, missing u.val a)*B := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf _).2 (u.property a)
  have he : p.expect (fun b => f (decode b))-(tableLaw u).expect (fun i => f (tablePoint i)) =
      (∑ b, g b*f (decode b)) - ∑ i, missing u.val i*f (vertex i) := by
    rw [table_apply,expect]
    simp only [g,sub_mul,Finset.sum_sub_distrib]
    ring
  rw [he,abs_le]
  constructor <;> linarith only [hl,hu,h₁,h₂]

def netError (S : Sym L) (M H : ℕ) :=
  modulus S*((1+qreal L)/M)+(qreal L/M+Fintype.card (Code L M)*(1/(H:ℝ)*qreal L))*S.markBound

theorem net_covers (S : Sym L) (M H : ℕ) [NeZero M] [NeZero H] :
    Covers S (directions (L := L) (M := M) (H := H)) (netError S M H) := by
  intro μ hm
  let u : Action L M H := ⟨quantize M H μ,quantize_ready hm⟩
  refine ⟨u,fun ν _ => ?_⟩
  have hi := table_expect u (bins M μ) (assigned μ)
    (f := S.probe ν) (B := S.markBound) (fun x => ⟨S.probe_nonneg _ _,S.probe_cap _ _⟩)
  have he : S.coupling (directions u).val ν =
      (tableLaw u).expect (fun i => S.probe ν (tablePoint i)) :=
    (tableLaw u).atoms_int _ _
  rw [he]
  apply (abs_sub_le _ ((bins M μ).expect (fun b => S.probe ν (decode b))) _).trans
  exact add_le_add (bins_probe S M μ ν) (hi.trans
    (mul_le_mul_of_nonneg_right (loss_mass μ) S.markBound_pos.le))

def denominator (L : Type) [Fintype L] [DecidableEq L] (M : ℕ) := M*Fintype.card (Code L M)

instance denominator_pos (L : Type) [Fintype L] [DecidableEq L] (M : ℕ) [NeZero M] :
    NeZero (denominator L M) :=
  ⟨by unfold denominator; exact Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne M)) Fintype.card_pos)⟩

def netConst (S : Sym L) := modulus S*(1+qreal L)+2*qreal L*S.markBound

omit [Nontrivial L] in
theorem net_identity (S : Sym L) (M : ℕ) [NeZero M] :
    netError S M (denominator L M) = netConst S/M := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hi : 0 < (Fintype.card (Code L M):ℝ) := by exact_mod_cast Fintype.card_pos
  unfold netError denominator netConst
  rw [Nat.cast_mul]; field_simp; ring

end Astra.Scheme
