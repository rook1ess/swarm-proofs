module
public import Visibility.ComplexProduct
public import Visibility.WickScalar

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Quadrature
open Complex Function
variable {D X J : Type*} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq J]
    {P : FiniteLaw X} {Z : X → ℝ} {N : ℕ}

def iid (P : FiniteLaw X) (D : Type*) [Fintype D] [DecidableEq D] :=
  pi fun _ : D => P

def form (Z : X → ℝ) (w : D → ℂ) (x : D → X) := ∑ i, w i * (Z (x i) : ℂ)

def forms (Z : X → ℝ) (s : Finset J) (v : J → D → ℂ) (x : D → X) :=
  ∏ j ∈ s, form Z (v j) x

def pairing (w v : D → ℂ) := ∑ i, w i * v i

def restForm (Z : X → ℝ) (w : D → ℂ) (x : D → X) (i : D) :=
  ∑ l ∈ Finset.univ.erase i, w l * (Z (x l) : ℂ)

omit [Fintype X] [DecidableEq J] in
theorem forms_update (s : Finset J) (v : J → D → ℂ) (x : D → X) (i : D) (a : X) :
    forms Z s v (update x i a) =
      affineProd s (fun j => v j i) (fun j => restForm Z (v j) x i) (Z a) := by
  unfold forms affineProd
  apply Finset.prod_congr rfl
  intro j _
  rw [form,← Finset.add_sum_erase _ _ (Finset.mem_univ i),update_self]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [update_of_ne (Finset.mem_erase.mp hk).1]

theorem wick_coord (h : NormalMoments P Z N) (s : Finset J)
    (v : J → D → ℂ) (hs : s.card ≤ N) (i : D) :
    avg (iid P D) (fun x => (Z (x i):ℂ)*forms Z s v x) =
      ∑ j ∈ s, v j i * avg (iid P D) (forms Z (s.erase j) v) := by
  unfold iid
  have he (s : Finset J) :
      avg (pi fun _ : D => P) (forms Z s v) =
      avg (pi fun _ : D => P) (fun x => avg P (fun a => forms Z s v (update x i a))) :=
    (avg_coord (fun _ : D => P) i (forms Z s v)).symm
  rw [← avg_coord (fun _ : D => P) i]
  simp_rw [he]
  simp only [update_self,forms_update]
  have hh (x : D → X) := wick_scalar h s (fun j => v j i)
    (fun j => restForm Z (v j) x i) hs
  simp only [hh,avg_sum,avg_mul]

theorem wick (h : NormalMoments P Z N) (s : Finset J) (v : J → D → ℂ)
    (hs : s.card ≤ N) (w : D → ℂ) :
    avg (iid P D) (fun x => form Z w x * forms Z s v x) =
      ∑ j ∈ s, pairing w (v j) * avg (iid P D) (forms Z (s.erase j) v) := by
  simp only [form,Finset.sum_mul,mul_assoc,avg_sum,avg_mul,wick_coord h s v hs]
  simp only [pairing,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end Quadrature
end Visibility
