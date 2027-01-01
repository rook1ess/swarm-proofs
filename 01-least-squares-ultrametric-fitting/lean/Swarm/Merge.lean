module
public import Swarm.Columns

@[expose] public section
noncomputable section
namespace Fit
open Finset TreeTail

abbrev Mat (ι : Type) := ι × ι → ℝ
abbrev Law (ι : Type) := ι × ι → ℝ → ℝ
abbrev Forest (ι : Type) := Finset (List ι)
variable {ι : Type}

structure Semi (x : Mat ι) : Prop where
  unit : ∀ e, 0 ≤ x e ∧ x e ≤ 1
  diag : ∀ i, x (i,i) = 0
  sym : ∀ i j, x (i,j) = x (j,i)
  tri : ∀ i j k, x (i,j) ≤ x (i,k) + x (k,j)

structure Strong (u : Mat ι) : Prop where
  sym : ∀ i j, u (i,j) = u (j,i)
  tri : ∀ i j k, u (i,j) ≤ max (u (i,k)) (u (k,j))

structure Ultra (u : Mat ι) : Prop extends Strong u where
  nn : ∀ e, 0 ≤ u e
  diag : ∀ i, u (i,i) = 0

def tail (L : Finset ℝ) (p : Law ι) (s : ℝ) : Mat ι :=
  fun e => ∑ h ∈ L, if s < h then p e h else 0

structure Feasible (L : Finset ℝ) (p : Law ι) : Prop where
  nn : ∀ e, ∀ h ∈ L, 0 ≤ p e h
  prob : ∀ e, ∑ h ∈ L, p e h = 1
  sym : ∀ i j, ∀ h ∈ L, p (i,j) h = p (j,i) h
  semi : ∀ s ∈ L, Semi (tail L p s)

variable {L : Finset ℝ} {p : Law ι} {s t : ℝ}

theorem Feasible.anti (hp : Feasible L p) (hst : s ≤ t) : tail L p t ≤ tail L p s := by
  intro e
  exact sum_le_sum fun h hh => by split_ifs <;> linarith [hp.nn e h hh]

def rect (a b : List ι) (x : Mat ι) :=
  (a.map fun i => (b.map fun j => x (i,j)).sum).sum

def cap (a b : List ι) : ℝ := delta * a.length * b.length

inductive History (x : Mat ι) : List ι → Prop
  | leaf (i : ι) : History x [i]
  | join {a b} : History x a → History x b → rect a b x ≤ cap a b → History x (a ++ b)

variable {x y : Mat ι} {a b : List ι} {P Q : Forest ι}

theorem map_sum_le (a : List ι) {f g : ι → ℝ} (h : ∀ i ∈ a, f i ≤ g i) :
    (a.map f).sum ≤ (a.map g).sum := by
  induction a with
  | nil => simp
  | cons i a ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem rect_le (a b : List ι) (h : x ≤ y) : rect a b x ≤ rect a b y :=
  map_sum_le a fun i _ => map_sum_le b fun j _ => h (i,j)

theorem History.mono (h : History x a) (le : y ≤ x) : History y a := by
  induction h with
  | leaf i => exact .leaf i
  | join _ _ hc ih jh => exact .join ih jh ((rect_le _ _ le).trans hc)

theorem History.ne (h : History x a) : a ≠ [] := by
  induction h with
  | leaf i => simp
  | join _ _ _ ih _ => simp [ih]

def Same (P : Forest ι) (i j : ι) := ∃ a ∈ P, i ∈ a ∧ j ∈ a

def Coarse (P Q : Forest ι) := ∀ i j, Same P i j → Same Q i j

theorem Coarse.trans {R : Forest ι} (h : Coarse P Q) (k : Coarse Q R) : Coarse P R :=
  fun i j hij => k i j (h i j hij)

structure Partition (P : Forest ι) : Prop where
  cover : ∀ i, ∃ a ∈ P, i ∈ a
  uniq : ∀ {a b}, a ∈ P → b ∈ P → ∀ {i}, i ∈ a → i ∈ b → a = b
  nd : ∀ a ∈ P, a.Nodup

theorem Partition.refl (h : Partition P) (i : ι) : Same P i i := by
  obtain ⟨a,ha,hi⟩ := h.cover i
  exact ⟨a,ha,hi,hi⟩

theorem Same.symm {i j : ι} (h : Same P i j) : Same P j i := by
  obtain ⟨a,ha,hi,hj⟩ := h
  exact ⟨a,ha,hj,hi⟩

theorem Partition.trans (h : Partition P) {i j k : ι}
    (hi : Same P i k) (hj : Same P k j) : Same P i j := by
  obtain ⟨a,ha,hi,hk⟩ := hi
  obtain ⟨b,hb,hk',hj⟩ := hj
  cases h.uniq ha hb hk hk'
  exact ⟨a,ha,hi,hj⟩

variable [DecidableEq ι]

def fuse (P : Forest ι) (a b : List ι) : Forest ι :=
  insert (a ++ b) ((P.erase a).erase b)

theorem mem_fuse (c : List ι) :
    c ∈ fuse P a b ↔ c = a ++ b ∨ c ≠ b ∧ c ≠ a ∧ c ∈ P := by
  simp [fuse]

theorem fuse_image (hc : a ∈ P) (u v : List ι) :
    ∃ d ∈ fuse P u v, ∀ i ∈ a, i ∈ d := by
  by_cases hu : a = u
  · subst a; exact ⟨_, mem_fuse _ |>.mpr (.inl rfl), fun _ hi => List.mem_append_left _ hi⟩
  by_cases hv : a = v
  · subst a; exact ⟨_, mem_fuse _ |>.mpr (.inl rfl), fun _ hi => List.mem_append_right _ hi⟩
  exact ⟨a, (mem_fuse _).mpr (.inr ⟨hv,hu,hc⟩), fun _ hi => hi⟩

theorem fuse_coarse (P : Forest ι) (a b : List ι) : Coarse P (fuse P a b) := by
  rintro i j ⟨c,hc,hi,hj⟩
  obtain ⟨d,hd,h⟩ := fuse_image hc a b
  exact ⟨d,hd,h i hi,h j hj⟩

theorem Partition.fuse (h : Partition P) (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) :
    Partition (Fit.fuse P a b) := by
  have sep {c : List ι} (hc : c ≠ b ∧ c ≠ a ∧ c ∈ P) {i : ι}
      (hi : i ∈ c) (hi' : i ∈ a ++ b) : False := by
    rcases List.mem_append.mp hi' with hu | hv
    · exact hc.2.1 (h.uniq hc.2.2 ha hi hu)
    · exact hc.1 (h.uniq hc.2.2 hb hi hv)
  constructor
  · intro i
    obtain ⟨c,hc,hi⟩ := h.cover i
    obtain ⟨d,hd,hs⟩ := fuse_image hc a b
    exact ⟨d,hd,hs i hi⟩
  · intro c d hc hd i hi hj
    rcases (mem_fuse _).mp hc with rfl | hc <;> rcases (mem_fuse _).mp hd with rfl | hd
    · rfl
    · exact (sep hd hj hi).elim
    · exact (sep hc hi hj).elim
    · exact h.uniq hc.2.2 hd.2.2 hi hj
  · intro c hc
    rcases (mem_fuse _).mp hc with rfl | hc
    · exact (h.nd _ ha).append (h.nd _ hb)
        (List.disjoint_left.mpr fun _ hi hj => hne (h.uniq ha hb hi hj))
    · exact h.nd _ hc.2.2

theorem fuse_lt (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) : (fuse P a b).card < P.card := by
  have hb' : b ∈ P.erase a := mem_erase.mpr ⟨Ne.symm hne,hb⟩
  have e := card_erase_of_mem ha
  have f := card_erase_of_mem hb'
  have g := card_insert_le (a ++ b) ((P.erase a).erase b)
  have k := card_pos.mpr ⟨b,hb'⟩
  unfold fuse
  omega

def Ready (x : Mat ι) (P : Forest ι) (a b : List ι) :=
  a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ rect a b x ≤ cap a b

def Stopped (x : Mat ι) (P : Forest ι) := ∀ a b, ¬ Ready x P a b

/-- One layer performs only legal binary merges and has to exhaust them. -/
inductive Stage (x : Mat ι) : Forest ι → Forest ι → Prop
  | stop {P : Forest ι} : Stopped x P → Stage x P P
  | join {P Q : Forest ι} {a b : List ι} : Ready x P a b → Stage x (fuse P a b) Q → Stage x P Q

theorem stage_exists (x : Mat ι) (P : Forest ι) : ∃ Q, Stage x P Q := by
  by_cases h : Stopped x P
  · exact ⟨P,.stop h⟩
  unfold Stopped at h
  push Not at h
  obtain ⟨a,b,hr⟩ := h
  obtain ⟨Q,hq⟩ := stage_exists x (fuse P a b)
  exact ⟨Q,.join hr hq⟩
termination_by P.card
decreasing_by exact fuse_lt hr.1 hr.2.1 hr.2.2.1

structure Good (x : Mat ι) (P : Forest ι) : Prop extends Partition P where
  hist : ∀ a ∈ P, History x a

theorem Stage.spec (st : Stage x P Q) (h : Good x P) :
    Good x Q ∧ Coarse P Q ∧ Stopped x Q := by
  induction st with
  | stop hs => exact ⟨h,fun _ _ => id,hs⟩
  | @join P Q a b hr _ ih =>
    obtain ⟨ha,hb,hn,hc⟩ := hr
    have hq : Good x (fuse P a b) := by
      refine ⟨h.toPartition.fuse ha hb hn,fun c hm => ?_⟩
      rcases (mem_fuse _).mp hm with rfl | hm
      · exact .join (h.hist _ ha) (h.hist _ hb) hc
      · exact h.hist _ hm.2.2
    obtain ⟨g,k,l⟩ := ih hq
    exact ⟨g,(fuse_coarse _ _ _).trans k,l⟩

theorem Stage.count (st : Stage x P Q) : Q.card ≤ P.card := by
  induction st with
  | stop => exact le_rfl
  | join hr _ ih => exact ih.trans (fuse_lt hr.1 hr.2.1 hr.2.2.1).le

variable [Fintype ι]
def singles (ι : Type) [Fintype ι] [DecidableEq ι] : Forest ι :=
  univ.image fun i => [i]

theorem singles_good (x : Mat ι) : Good x (singles ι) := by
  constructor
  · constructor
    · intro i; exact ⟨[i], by simp [singles], by simp⟩
    · simp [singles]; grind
    · simp [singles]
  · simp [singles, History.leaf]

#print axioms stage_exists
#print axioms Stage.spec

end Fit
end
end
