module
public import Swarm.LP

@[expose] public section
namespace Fit
open Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- One representative per unordered pair. Input elsewhere is ignored. -/
def edges (ι : Type) [Fintype ι] [LinearOrder ι] :=
  (univ : Finset (ι × ι)).filter fun e => e.1 < e.2

section Generic
variable {K : Type} [LinearOrder K] [Zero K]
def base (D : ι × ι → K) :=
  if (edges ι).Nonempty then (edges ι).image (fun e => max 0 (D e)) else {0}

theorem base_ne (D : ι × ι → K) : (base D).Nonempty := by
  unfold base
  split
  · exact Nonempty.image ‹_› _
  · simp

def floorH (D : ι × ι → K) := (base D).min' (base_ne D)
def ceilH (D : ι × ι → K) := (base D).max' (base_ne D)

def padded (D : ι × ι → K) (e : ι × ι) :=
  if e.1 = e.2 then floorH D else if e.1 < e.2 then D e else D e.swap

def clean (U : ι × ι → K) (e : ι × ι) := if e.1 = e.2 then 0 else U e

theorem base_nn (D : ι × ι → K) (x) (hx : x ∈ base D) : 0 ≤ x := by
  unfold base at hx
  split at hx
  · obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    exact le_max_left ..
  · simp at hx; exact hx.ge

theorem floor_nn (D : ι × ι → K) : 0 ≤ floorH D :=
  base_nn D _ (min'_mem _ _)

theorem base_mem (D : ι × ι → K) {i j : ι} (h : i < j) : max 0 (D (i,j)) ∈ base D := by
  have hm : (i,j) ∈ edges ι := by simp [edges,h]
  rw [base,ite_eq_left (show (edges ι).Nonempty from ⟨_,hm⟩)]
  exact mem_image_of_mem _ hm

theorem padded_mem (D : ι × ι → K) (e) : max 0 (padded D e) ∈ base D := by
  unfold padded
  split
  · rw [max_eq_right (floor_nn D)]
    exact min'_mem _ _
  · split
    · exact base_mem D ‹_›
    · exact base_mem D (by grind)

theorem padded_sym (D : ι × ι → K) (i j) : padded D (i,j) = padded D (j,i) := by
  simp only [padded,Prod.swap_prod_mk]
  split_ifs <;> grind

theorem base_card (D : ι × ι → K) (h : (edges ι).Nonempty) :
    (base D).card ≤ (edges ι).card := by
  rw [base,ite_eq_left h]
  exact card_image_le

end Generic

def grid {K : Type} [LinearOrder K] [Field K] (D : ι × ι → K) := mesh (base D)

noncomputable section
variable {D U V : Mat ι}

def sse (D U : Mat ι) := ∑ e ∈ edges ι, (U e - D e)^2

theorem grid_ne (D : Mat ι) : (grid D).Nonempty := (base_ne D).mono (mesh_sub _)
theorem grid_floor (D : Mat ι) (s) (hs : s ∈ grid D) : floorH D ≤ s :=
  mesh_lower (B := base D) (fun x hx => (base D).min'_le x hx) _ hs

theorem loss_double (D : Mat ι) (hu : Strong U) (hd : ∀ i, U (i,i) = floorH D) :
    loss (padded D) U = 2 * sse D (clean U) := by
  let f := fun e : ι × ι => if e.1 < e.2 then (clean U e - D e)^2 else 0
  have h (i j : ι) (hi : i < j) :
      (U (i,j) - padded D (i,j))^2 = f (i,j) + f (j,i) := by
    simp [padded,clean,f,hi,hi.ne,hi.not_gt]
  have he (e : ι × ι) : (U e - padded D e)^2 = f e + f e.swap := by
    obtain ⟨i,j⟩ := e
    rcases lt_trichotomy i j with hi | rfl | hi
    · exact h _ _ hi
    · simp [padded,f,hd]
    · rw [hu.sym,padded_sym,add_comm]; exact h _ _ hi
  have hs : ∑ e, f e = sse D (clean U) := by rw [sse,edges,sum_filter]
  unfold loss
  rw [sum_congr rfl (fun i _ => he i),sum_add_distrib,
    show (∑ e : ι × ι, f e.swap) = ∑ e, f e from (Equiv.prodComm ι ι).sum_comp f,hs,two_mul]

omit [Fintype ι] in
theorem clean_ultra (hu : Strong U) (hn : ∀ e, 0 ≤ U e) : Ultra (clean U) := by
  refine ⟨⟨?_,?_⟩,?_,fun _ => by simp [clean]⟩
  · intro i j; simp only [clean,hu.sym i j,eq_comm (a := i) (b := j)]
  · intro i j k
    have h := hu.tri i j k
    have a := hn (i,k)
    have b := hn (k,j)
    simp only [clean]
    split_ifs <;> grind
  · intro e; unfold clean; split
    · exact le_rfl
    · exact hn e

def clampV (D V : Mat ι) : Mat ι := fun e => max (floorH D) (min (ceilH D) (V e))

theorem clamp_box (D : Mat ι) (hv : Ultra V) :
    clampV D V ∈ box ι (floorH D) (ceilH D) := by
  have h : floorH D ≤ ceilH D := min'_le _ _ (max'_mem _ _)
  refine ⟨⟨fun e => le_max_left ..,fun e => max_le h (min_le_left ..)⟩,?_,?_⟩
  · exact hv.toStrong.map (fun v => max (floorH D) (min (ceilH D) v))
      (fun _ _ he => max_le_max le_rfl (min_le_min le_rfl he))
  · intro i
    rw [clampV,hv.diag,max_eq_left ((min_le_right ..).trans (floor_nn D))]

theorem clamp_cost (D : Mat ι) (hv : Ultra V) :
    loss (padded D) (clampV D V) ≤ 2 * sse D V := by
  have hc := clamp_box D hv
  rw [loss_double D hc.2.1 hc.2.2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro e he
  have hlt := (mem_filter.mp he).2
  have hm := base_mem D hlt
  have hl : floorH D ≤ max 0 (D e) := min'_le _ _ hm
  have hr : max 0 (D e) ≤ ceilH D := le_max' _ _ hm
  have h := hv.nn e
  rw [clean,ite_eq_right (ne_of_lt hlt),clampV,← sq_abs,← sq_abs (V e - D e)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simp only [abs_le,max_def,min_def] at *
  split_ifs at * <;> constructor <;> linarith [le_abs_self (V e-D e),neg_le_abs (V e-D e)]

#print axioms loss_double
#print axioms clamp_cost
end
end Fit
end
