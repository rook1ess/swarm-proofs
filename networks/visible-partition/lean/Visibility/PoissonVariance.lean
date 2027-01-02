module
public import Visibility.PoissonWindow

@[expose] public section
noncomputable section
namespace Visibility
open Astra Astra.FiniteLaw Filter Topology

namespace MarkFlow
open Pin Real
variable {X Y Z L I : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype I]
  (P : FiniteLaw X) (W : Side X Y) (V : Side X Z)

variable {k : ℕ} {B : ℝ}

open Function
variable {n : ℕ} {C D : ℝ}

open DegreeTest
variable {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (F : Eval X)

variable {a s t U : ℝ}

def GateEstimate (a U C : ℝ) : Prop :=
  ∀ p : ℝ, ∀ hp : p ∈ Set.Ioo (0:ℝ) 1, ∀ m k : ℕ, 0 < k → m*p/a ≤ U → k*p/a ≤ U →
    let R := gate V hp
    let Q := later W R m
    let L₀ := trialGap P Q V R k
    signalVariance P (later Q R k) V ≤ C*(L₀^2+(k*p+a*L₀)/(k*p)^2)

theorem from_gates (ha : 0 < a) (hs : 0 < s) (ht : s ≤ t) (hU : t ≤ U)
    (h : GateEstimate P W V a U C) :
    let L₀ := observed P W V a V.info (t+s)-observed P W V a V.info (t-s)
    fieldVariance P W V a t ≤ C*(L₀^2+(s+L₀)/(a*s^2)) := by
  intro L₀
  let m := slots (a*(t-s))
  let k := slots (a*s)
  have h₁ := mul_nonneg ha.le (sub_nonneg.mpr ht)
  have h₂ := mul_pos ha hs
  have hm : Tendsto (fun p => (m p:ℝ)*p) (𝓝[>] 0) (𝓝 (a*(t-s))) := slots_limit h₁
  have hk : Tendsto (fun p => (k p:ℝ)*p) (𝓝[>] 0) (𝓝 (a*s)) := slots_limit h₂.le
  have hc := add_count hm hk
  rw [show a*(t-s)+a*s=a*t by ring] at hc
  have hh := endpoints_limit P W V hm hk
  have hd := ((hh.pow 2).add ((hk.add (hh.const_mul a)).div (hk.pow 2)
    (pow_ne_zero _ h₂.ne'))).const_mul C
  have eq : (a*s+a*L₀)/(a*s)^2 = (s+L₀)/(a*s^2) := by field_simp
  rw [← eq]
  apply le_of_tendsto_of_tendsto (center_limit P W V hc) hd
  filter_upwards [positive_gate,hk.eventually (lt_mem_nhds h₂)] with p hp hkp
  have hk' : 0 < k p := Nat.pos_of_ne_zero fun he => by simp [he] at hkp
  have bound {x : ℝ} (hx : 0 ≤ a*x) (hxu : x ≤ U) :
      (slots (a*x) p : ℝ)*p/a ≤ U := by
    rw [div_le_iff₀ ha,mul_comm U]
    exact (slots_upper hx hp.1).trans (mul_le_mul_of_nonneg_left hxu ha.le)
  have he := h p hp (m p) (k p) hk'
    (bound h₁ ((sub_le_self _ hs.le).trans hU)) (bound h₂.le (ht.trans hU))
  dsimp only at he
  rw [active_middle,active_endpoints] at he
  exact he

end MarkFlow
end Visibility
