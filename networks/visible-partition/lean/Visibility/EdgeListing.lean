module
public import Visibility.SlotDegree
public import Astra.Graph
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace Listing
open Quadrature
variable {n m : ℕ}

def used (g : Graph n) := Finset.univ.filter (fun e => g e = true)
def count (g : Graph n) := (used g).card
def incidence (i : Fin n) (e : Edge n) :=
  (if e.val.1 = i then 1 else 0) + (if e.val.2 = i then 1 else (0:ℕ))
def degrees (g : Graph n) (i : Fin n) := ∑ e ∈ used g, incidence i e

abbrev Fixed (n m : ℕ) := {g : Graph n // count g = m}
abbrev Ordering (m : ℕ) := Equiv.Perm (Fin m)
abbrev Direction (m : ℕ) := Fin m → Bool
abbrev Copies (n m : ℕ) := Fixed n m × Ordering m × Direction m
abbrev Ends (n m : ℕ) := Slots (Fin m) → Fin n

def arrange (g : Fixed n m) (σ : Ordering m) : Fin m ≃ ↥(used g.val) :=
  σ.trans (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans g.property)).symm

def listed (g : Fixed n m) (σ : Ordering m) (i : Fin m) : Edge n := arrange g σ i

theorem listed_iff (g : Fixed n m) (σ : Ordering m) (e : Edge n) :
    g.val e = true ↔ ∃ i, listed g σ i = e := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (arrange g σ).surjective ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  rintro ⟨i,rfl⟩
  exact (Finset.mem_filter.mp (arrange g σ i).property).2

theorem listed_det {g h : Fixed n m} {σ τ : Ordering m}
    (he : listed g σ = listed h τ) : g = h ∧ σ = τ := by
  have hh : g = h := by
    apply Subtype.ext
    funext e
    apply Bool.eq_iff_iff.mpr
    rw [listed_iff g σ,listed_iff h τ,he]
  subst h
  refine ⟨rfl,Equiv.ext fun i => ?_⟩
  have ha : arrange g σ i = arrange g τ i := Subtype.ext (congrFun he i)
  exact (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans g.property)).symm.injective ha

def endpoint (e : Edge n) (b t : Bool) : Fin n :=
  if b = t then e.val.1 else e.val.2

theorem endpoints_det {e f : Edge n} {b c : Bool}
    (h : ∀ t, endpoint e b t = endpoint f c t) : e = f ∧ b = c := by
  have h₁ := h false
  have h₂ := h true
  have he := e.property
  have hf := f.property
  cases b <;> cases c <;> simp [endpoint] at h₁ h₂ ⊢
  · exact Subtype.ext (Prod.ext h₁ h₂)
  · omega
  · omega
  · exact Subtype.ext (Prod.ext h₂ h₁)

def encode (p : Copies n m) : Ends n m :=
  fun i => endpoint (listed p.1 p.2.1 i.1) (p.2.2 i.1) i.2

theorem encode_injective (n m : ℕ) : Function.Injective (encode (n := n) (m := m)) := by
  rintro ⟨g,σ,b⟩ ⟨h,τ,c⟩ he
  have hx (i) : listed g σ i = listed h τ i ∧ b i = c i :=
    endpoints_det fun t => congrFun he (i,t)
  obtain ⟨hg,hσ⟩ := listed_det (funext fun i => (hx i).1)
  exact Prod.ext hg (Prod.ext hσ (funext fun i => (hx i).2))

end Listing
end Visibility
