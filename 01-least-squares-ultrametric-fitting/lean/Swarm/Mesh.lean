module
public import Swarm.Rounding

@[expose] public section
namespace Fit
open Finset
section Construction
variable {K : Type} [LinearOrder K]

def gaps (B : Finset K) := (B ×ˢ B).filter fun z =>
  z.1 < z.2 ∧ ∀ x ∈ B, x ≤ z.1 ∨ z.2 ≤ x

theorem gap_mem {B : Finset K} {l r} :
    (l,r) ∈ gaps B ↔ l ∈ B ∧ r ∈ B ∧ l < r ∧ ∀ x ∈ B, x ≤ l ∨ r ≤ x := by
  simp [gaps,and_assoc]

theorem gaps_card (B : Finset K) : (gaps B).card ≤ B.card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨l,r⟩ h
    exact (gap_mem.mp h).1
  · rintro ⟨l,r⟩ h ⟨u,v⟩ k e
    change l = u at e
    subst u
    obtain ⟨_,hr,hlr,hg⟩ := gap_mem.mp h
    obtain ⟨_,hv,hlv,hf⟩ := gap_mem.mp k
    have := le_antisymm ((hg v hv).resolve_left hlv.not_ge) ((hf r hr).resolve_left hlr.not_ge)
    exact Prod.ext rfl this

variable [Field K]
def tick (l r : K) (k : ℕ) := l + (k:K) * (r-l) / 20

def mesh (B : Finset K) :=
  B ∪ (gaps B).biUnion (fun z => (Icc 1 19).image (tick z.1 z.2))

theorem mesh_sub (B : Finset K) : B ⊆ mesh B := subset_union_left

theorem mesh_card (B : Finset K) : (mesh B).card ≤ 20 * B.card := by
  unfold mesh
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_left card_biUnion_le _).trans
  have h := sum_le_card_nsmul (gaps B) (fun z => ((Icc 1 19).image (tick z.1 z.2)).card)
    19 (fun _ _ => card_image_le.trans (by rw [Nat.card_Icc]))
  rw [smul_eq_mul] at h
  have := gaps_card B
  omega

end Construction
noncomputable section
variable {B : Finset ℝ} {l r v : ℝ}

theorem mesh_lower (hl : ∀ x ∈ B, l ≤ x) : ∀ x ∈ mesh B, l ≤ x := by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact hl _ hx
  obtain ⟨⟨a,b⟩,h,ht⟩ := mem_biUnion.mp hx
  obtain ⟨ha,_,hab,_⟩ := gap_mem.mp h
  obtain ⟨k,_,rfl⟩ := mem_image.mp ht
  change l ≤ a + (k:ℝ) * (b-a) / 20
  exact (hl a ha).trans (le_add_of_nonneg_right (by have := sub_pos.mpr hab; positivity))

theorem tick_mem (h : (l,r) ∈ gaps B) {k : ℕ} (hk : k ≤ 20) : tick l r k ∈ mesh B := by
  by_cases hk' : k = 0
  · simpa [tick,hk'] using mesh_sub B (gap_mem.mp h).1
  by_cases hk'' : k = 20
  · rw [hk'',show tick l r 20 = r by norm_num [tick]]
    exact mesh_sub B (gap_mem.mp h).2.1
  exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨(l,r),h,
    mem_image.mpr ⟨k,mem_Icc.mpr (by omega),rfl⟩⟩))

theorem has_gap (hB : B.Nonempty) (hv : v ∉ B)
    (h1 : B.min' hB ≤ v) (h2 : v ≤ B.max' hB) :
    ∃ l r, (l,r) ∈ gaps B ∧ l < v ∧ v < r := by
  let A := B.filter fun x => x ≤ v
  let C := B.filter fun x => v ≤ x
  have hA : A.Nonempty := ⟨_,mem_filter.mpr ⟨B.min'_mem _,h1⟩⟩
  have hC : C.Nonempty := ⟨_,mem_filter.mpr ⟨B.max'_mem _,h2⟩⟩
  obtain ⟨hl,h₁⟩ := mem_filter.mp (A.max'_mem hA)
  obtain ⟨hr,h₂⟩ := mem_filter.mp (C.min'_mem hC)
  have h₃ : A.max' hA < v := lt_of_le_of_ne h₁ (fun e => hv (e ▸ hl))
  have h₄ : v < C.min' hC := lt_of_le_of_ne h₂ (fun e => hv (e.symm ▸ hr))
  refine ⟨_,_,gap_mem.mpr ⟨hl,hr,h₃.trans h₄,?_⟩,h₃,h₄⟩
  intro x hx
  rcases le_total x v with h | h
  · exact .inl (A.le_max' _ (mem_filter.mpr ⟨hx,h⟩))
  · exact .inr (C.min'_le _ (mem_filter.mpr ⟨hx,h⟩))

theorem near_tick (h : (l,r) ∈ gaps B) (hl : l < v) (hr : v < r) :
    ∃ q ∈ mesh B, 40 * |q-v| ≤ r-l := by
  have hp := sub_pos.mpr (hl.trans hr)
  let z := 20 * (v-l) / (r-l) + 1/2
  have hz : 0 ≤ z := by unfold z; have := sub_pos.mpr hl; positivity
  have hz' : z < 21 := by
    unfold z
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ hp]
    linarith
  let n := ⌊z⌋₊
  have hn : n ≤ 20 := Nat.le_of_lt_succ ((Nat.floor_lt hz).mpr (by norm_num; exact hz'))
  have lo := Nat.floor_le hz
  have hi := Nat.lt_floor_add_one z
  change (n:ℝ) ≤ 20 * (v-l) / (r-l) + 1/2 at lo
  change 20 * (v-l) / (r-l) + 1/2 < (n:ℝ) + 1 at hi
  rw [← sub_le_iff_le_add,le_div_iff₀ hp] at lo
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ hp] at hi
  refine ⟨_,tick_mem h hn,?_⟩
  unfold tick
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 40),← abs_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A single fixed choice at ties suffices for monotonicity. -/
theorem nearest (hB : B.Nonempty) :
    ∃ q : ℝ → ℝ, Monotone q ∧ (∀ v, q v ∈ mesh B) ∧
      (∀ v ∈ B, q v = v) ∧ (∀ v, ∀ x ∈ mesh B, |q v - v| ≤ |x - v|) := by
  choose q hm he using fun v : ℝ => (mesh B).exists_min_image (fun x => |x-v|)
    (hB.mono (mesh_sub B))
  refine ⟨q,?_,hm,?_,he⟩
  · rw [monotone_iff_forall_lt]
    intro a b h
    by_contra! hn
    have p := pow_le_pow_left₀ (abs_nonneg _) (he a _ (hm b)) 2
    have r := pow_le_pow_left₀ (abs_nonneg _) (he b _ (hm a)) 2
    simp only [sq_abs] at p r
    linarith only [p,r,mul_pos (sub_pos.mpr h) (sub_pos.mpr hn)]
  · intro v hv
    have h := he v v (mesh_sub B hv)
    simpa [sub_eq_zero] using h

#print axioms mesh_card
#print axioms near_tick
#print axioms nearest
end
end Fit
end
