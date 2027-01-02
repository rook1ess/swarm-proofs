module

public import Astra.OriginalMain

@[expose] public section
noncomputable section
namespace Astra.Sym
open Filter Topology Supply

variable {L : Type} [Fintype L] [DecidableEq L] [Nontrivial L] (S : Sym L) {t u R : ℝ}

def winners (t : ℝ) := {x : Balanced L | Invariant x.val ∧ S.Fixed t x.val ∧ S.Φ t x.val = S.F t}
def energies (t : ℝ) :=
  {r : ℝ | ∃ μ : Law L, S.Fixed t μ ∧ S.Φ t μ = S.F t ∧ S.Hamiltonian μ = r}

omit [DecidableEq L] [Nontrivial L] in
theorem H_continuous : Continuous (fun x : Balanced L => S.Hamiltonian x.val) :=
  (S.coupling_continuous.comp (continuous_subtype_val.prodMk continuous_subtype_val)).div_const _

theorem winners_nonempty (ht : 0 ≤ t) : (S.winners t).Nonempty := by
  obtain ⟨μ,hi,hf,he⟩ := S.symmetric_optimum ht
  exact ⟨⟨μ,hf.1⟩,hi,hf,he⟩

omit [DecidableEq L] in
theorem winners_compact (ht : 0 ≤ t) : IsCompact (S.winners t) := by
  have he : S.winners t = {x : Balanced L | Invariant x.val} ∩
      ({x | S.iterateBP ht x = x} ∩ {x | S.Φ t x.val = S.F t}) := by
    ext x
    simp only [winners,Set.mem_ofPred_eq,Set.mem_inter_iff,S.iter_eq_iff]
  rw [he]
  exact (invariant_closed.inter ((S.fixed_compact ht).isClosed.inter
    (isClosed_eq (S.Φ_continuous ht) continuous_const))).isCompact

def locus (R : ℝ) (P : ℝ → Prop) :=
  (fun z : Domain L R => z.1.val) '' {z | z.2 ∈ S.winners z.1.val ∧ P (S.Hamiltonian z.2.val)}

theorem locus_closed (R : ℝ) {P : ℝ → Prop} (hP : IsClosed {r | P r}) :
    IsClosed (S.locus R P) := by
  let X := {z : Domain L R | z.2 ∈ S.winners z.1.val ∧ P (S.Hamiltonian z.2.val)}
  have hF : Continuous (fun z : Domain L R => S.F z.1.val) := by
    have hc : Continuous (fun x : Set.Icc (0:ℝ) R => S.free x.val blank) :=
      continuousOn_iff_continuous_domRestrict.mp (S.free_cont blank R)
    have he : (fun z : Domain L R => S.F z.1.val) =
        fun z => S.free z.1.val blank :=
      funext fun z => (S.free_empty z.1.property.1).symm
    rw [he]
    exact hc.comp continuous_fst
  have he : X = {z : Domain L R | Invariant z.2.val} ∩
      ({z | S.jointBP R z = z.2} ∩ {z | S.jointΦ R z = S.F z.1.val}) ∩
      {z | P (S.Hamiltonian z.2.val)} := by
    ext z
    simp only [X,winners,Set.mem_ofPred_eq,Set.mem_inter_iff,jointBP,jointΦ,S.iter_eq_iff]
  have hc : IsCompact X := by
    rw [he]
    exact (((invariant_closed.preimage continuous_snd).inter
      ((isClosed_eq (S.jointBP_cont R) continuous_snd).inter
        (isClosed_eq (S.jointΦ_cont R) hF))).inter
      (hP.preimage (S.H_continuous.comp continuous_snd))).isCompact
  exact (hc.image (continuous_subtype_val.comp continuous_fst)).isClosed

theorem winners_near (ht : 0 < t) {P : ℝ → Prop} (hP : IsClosed {r | P r})
    (hh : ∀ x ∈ S.winners t, ¬P (S.Hamiltonian x.val)) :
    ∀ᶠ u in 𝓝 t, ∀ x ∈ S.winners u, ¬P (S.Hamiltonian x.val) := by
  have hu : t ∉ S.locus (t+1) P := by
    rintro ⟨z,⟨hx,hp⟩,he⟩
    have he' : z.1.val = t := he
    exact hh z.2 (by rw [← congrArg S.winners he']; exact hx) hp
  filter_upwards [(S.locus_closed _ hP).isOpen_compl.mem_nhds hu,lt_mem_nhds ht,
    gt_mem_nhds (show t < t+1 by linarith)] with u h₀ h₁ h₂
  exact fun x hx hp => h₀ ⟨(⟨u,h₁.le,h₂.le⟩,x),⟨hx,hp⟩,rfl⟩

end Astra.Sym
