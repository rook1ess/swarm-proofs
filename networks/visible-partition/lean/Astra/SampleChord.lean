module

public import Astra.OrderedGap

@[expose] public section
noncomputable section
namespace Astra
variable {L : Type} [Fintype L] {k : ℕ} {f : Msg L → ℝ}

theorem msgGap_square (x y : Msg L) : msgGap y x^2 ≤ qreal L * chordSq x y := by
  simpa only [msgGap,Finset.card_univ,sq_abs,chordSq,qreal] using
    sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |y.val i-x.val i|)

theorem SampleTest.chord (h : SampleTest k f) :
    ∃ d, HasChord f d ∧ ∀ x y, |d x y| ≤ (k:ℝ)^2*msgGap y x^2 := by
  induction h with
  | zero c hc =>
    refine ⟨fun _ _ => 0,⟨continuous_const,fun _ => rfl,fun _ =>
      ⟨fun _ => c,fun y => by rw [linear_const,add_zero]⟩⟩,?_⟩
    simp
  | @step k g hg ih =>
    choose d hd he using ih
    let D (x y : Msg L) := ∑ i, (x.val i*d i x y+(y.val i-x.val i)*(g i y-g i x))
    refine ⟨D,⟨(SampleTest.step g hg).cont,?_,?_⟩,?_⟩
    · intro x
      exact Finset.sum_eq_zero fun i _ => by simp [(hd i).zero]
    · intro x
      choose c hc using fun i => (hd i).line x
      classical
      let a i j := (if i=j then g i x else 0) + x.val i*(c i j-g i x)
      refine ⟨fun j => ∑ i, a i j,fun y => ?_⟩
      have ha i : linearTest (a i) y = y.val i*g i x+x.val i*(linearTest (c i) y-g i x) := by
        unfold a
        simp only [linearTest,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
          Finset.mem_univ,↓reduceIte,mul_assoc,← Finset.mul_sum,sub_mul,Finset.sum_sub_distrib,y.property.2]
        ring
      have hs : linearTest (fun j => ∑ i, a i j) y = ∑ i, linearTest (a i) y := by
        simp only [linearTest,Finset.sum_mul]
        exact Finset.sum_comm
      rw [hs]
      unfold D
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [ha,hc i y];ring
    · intro x y
      have ht i : |x.val i*d i x y+(y.val i-x.val i)*(g i y-g i x)| ≤
          x.val i*((k:ℝ)^2*msgGap y x^2) + |y.val i-x.val i| *(k*msgGap y x) := by
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul,abs_of_nonneg (x.property.1 _)]
        exact add_le_add (mul_le_mul_of_nonneg_left (he i x y) (x.property.1 _))
          (mul_le_mul_of_nonneg_left ((hg i).lip y x) (abs_nonneg _))
      apply ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ht i))).trans
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,x.property.2,Nat.cast_succ]
      change 1*((k:ℝ)^2*msgGap y x^2) + msgGap y x*(k*msgGap y x) ≤ _
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (msgGap y x)),
        sq_nonneg (msgGap y x)]

theorem SampleTest.ordered {μ ν : Law L} (hf : SampleTest k f) (h : Refines μ ν) :
    |gapEval ν μ f| ≤ (k:ℝ)^2*qreal L*gapEval ν μ purity := by
  obtain ⟨d,hd,he⟩ := hf.chord
  have hq (x y : Msg L) : |d x y| ≤ (k:ℝ)^2*qreal L*chordSq x y := by
    rw [mul_assoc]
    exact (he x y).trans (mul_le_mul_of_nonneg_left (msgGap_square x y) (sq_nonneg _))
  rw [abs_le]
  constructor
  · have ht := hd.compare purity_chord h (-1) ((k:ℝ)^2*qreal L)
      (fun x y => by linarith only [(abs_le.mp (hq x y)).1])
    linarith only [ht]
  · simpa only [one_mul] using hd.compare purity_chord h 1 ((k:ℝ)^2*qreal L)
      (fun x y => by rw [one_mul]; exact (abs_le.mp (hq x y)).2)

end Astra
