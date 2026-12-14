module

public import Hilbert16.Flags.DeckCover

@[expose] public section

/-! A single active row or junction controls all the ordinary
variables at once, even if some of the rows agree identically. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

local notation "C" => D.channel bg i T
local notation "t" => (Fin.val i+1)
local notation "g" => D.actual bg ε t

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)

variable {j : Fin (n+1)}
local notation "χ" => D.gates bg ε
local notation "W" => (fun j => D.shift bg ε (Fin.val j+1))

local notation "w" => (fun r a => component (D.row r) a)
local notation "u" => (fun r a => component (W r) a)
local notation "Belt" => (fun r a x => mixture (χ x r) (w r a x) (w (prev r) a x))

def Summit (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (A B p ε : ℝ) (i j : Fin (n+1)) (x : β × ℂ) :=
  x.2 ∈ L.targetActive (D.a x.1) (background bg D.seed x.1) A B p j (5*ε) ∧
  ((i=j ∧ D.shift bg ε (i.val+1) x.1 =ᶠ[𝓝 x.2] D.row j x.1) ∨
    (i < j ∧ Highest (D.gates bg ε x.1) x.2 j ∧
      ((D.shift bg ε (i.val+1) x.1 =ᶠ[𝓝 x.2] D.row j x.1 ∧ D.shift bg ε 0 x.1 x.2 = D.row j x.1 x.2) ∨
        (¬ D.gates bg ε x.1 j =ᶠ[𝓝 x.2] 1 ∧ ∀ a,component (D.shift bg ε (i.val+1)) a x.1 =ᶠ[𝓝 x.2]
          mixture (D.gates bg ε x.1 j) (component (D.row j) a x.1) (component (D.row (prev j)) a x.1)))))

omit [m.NeBot] [l.NeBot] in
lemma summit {x : β × ℂ} (ht : L.Tapers (D.a x.1) (b₀ x.1) ε A B p x.2)
    (hz : x.2 ∈ L.targetZone (D.a x.1) (b₀ x.1) A B p i) : ∃ j,D.Summit bg A B p ε i j x := by
  let s := fun a j => w j a x.1
  let f := fun a => component D.seed a x.1
  by_cases hh : ∀ j,i < j → χ x.1 j =ᶠ[𝓝 x.2] 0
  · refine ⟨i,ht.active hz hh,Or.inl ⟨rfl,?_⟩⟩
    exact (eventually_all.mpr fun a => fullBlend_own (s a) (f a) hh).mono fun _ he => funext he
  obtain ha|⟨j,hj⟩ := highest_cases (χ x.1) x.2
  · exact (hh fun r _ => ha r).elim
  have hij : i < j := lt_of_not_ge fun hv => hh fun r hr => hj.2 _ (hv.trans_lt hr)
  refine ⟨j,(ht.highest hj).2,Or.inr ⟨hij,hj,?_⟩⟩
  by_cases hv : χ x.1 j =ᶠ[𝓝 x.2] 1
  · left
    have he (v : ℕ) (hh : v ≤ j.val+1) : V ε v x.1 =ᶠ[𝓝 x.2] D.row j x.1 :=
      (eventually_all.mpr fun a => hj.inner (s a) (f a) v hh hv).mono fun _ he => funext he
    exact ⟨he _ (Nat.add_le_add_right hij.le 1),(he _ (Nat.zero_le _)).eq_of_nhds⟩
  refine Or.inr ⟨hv,fun a => ?_⟩
  have he := ht.mixture_at (s a) (f a) hj (show i.val+1 ≤ j.val from hij)
  rw [lowerField,ite_eq_right ((Fin.zero_le _).trans_lt hij).ne'] at he
  exact he

structure Charges (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (A B p ε : ℝ) : Prop where
  half : ε ≤ 1/10
  defect : ∀ i a,∃ r>0,∀ᶠ x in D.active bg B i A p (5*ε),
    L.JetDamped i (D.raw bg i x) r (defectSize 2 (component (D.row i) a x.1) x.2)
  belt : ∀ i a,i ≠ 0 → ∃ r>0,∀ᶠ x in (D.sample bg B).belt i ε,
    defectSize 1 (mixture (D.gates bg ε x.1 i) (component (D.row i) a x.1) (component (D.row (prev i)) a x.1))
      x.2 ≤ Real.exp (-r*(D.sample bg B).depthCost i x)

omit [m.NeBot] in
include H in
theorem Data.charges : ∀ᶠ ε in 𝓝[>] (0:ℝ),D.Charges bg A B p ε := by
  have hw (i a) : ∀ᶠ ε in 𝓝[>] (0:ℝ),i ≠ 0 → ∃ r>0,∀ᶠ x in (X).belt i ε,
      defectSize 1 (mixture (D.gates bg ε x.1 i) (w i a x.1) (w (prev i) a x.1)) x.2 ≤ Real.exp (-r*(X).depthCost i x) := by
    by_cases hi : i=0
    · exact .of_forall fun _ he => (he hi).elim
    exact (H.draft.belt_decay H.analytic H.symmetry H.rows H.more H.next H.fixed H.ample H.low H.radius a hi H.room).mono fun _ he _ => he
  filter_upwards [TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/10),
    ArcCenters.taper_width.eventually (eventually_all.mpr fun i => eventually_all.mpr (H.rows.defect i)),
    eventually_all.mpr fun i => eventually_all.mpr (hw i)] with ε he hd hh
  exact ⟨he.2,hd,hh⟩

end Deck
end Hilbert16.Flags.Layout

