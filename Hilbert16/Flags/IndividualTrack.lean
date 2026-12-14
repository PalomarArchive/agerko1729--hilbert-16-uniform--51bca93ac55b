module

public import Hilbert16.Flags.DeckRestore
public import Hilbert16.Flags.IndividualZone

@[expose] public section

/-! An exponential comparison transfers to each individual
path since the real phase still tends to infinity there. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : β × ℂ → Point n (ι→ℂ)}

local notation "ℛ" => T.points 0 (T.zone i)


open Expansion
def RapidTrack (i : Fin (n+1)) (g : β × ℂ → Point n (ι→ℂ)) :=
  ∀ j ≤ i, Decays (T.points 0 (T.zone i)) (T.re i) (coord j ∘ g - T.Z j)

variable {T}
omit [Fintype ι] in
theorem RapidTrack.each (h : T.RapidTrack i g) : ∀ᶠ a in m,(T.D a).moving.Tracks i (restrictAt a g) := by
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j ≤ i
  swap
  · exact .of_forall fun _ ha => (hj ha).elim
  obtain ⟨r,hr,C,hC⟩ := h j hj
  filter_upwards [T.each hC] with a ha _
  have h : Decays ((T.D a).moving.points 0 ((T.D a).moving.zone i)) ((T.D a).moving.re i)
      (coord j ∘ restrictAt a g - (T.D a).moving.Z j) := ⟨r,hr,C,ha⟩
  exact h.tendsto ((T.D a).moving.re_large i 0)

end Hilbert16.Flags.Layout.Moving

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



include h hR H hu G
theorem Bounds.rapid : T.RapidTrack i g := by
  intro j hj
  by_cases hi : i=0
  · have hf : ¬L.dep j := by simpa [le_antisymm (hj.trans_eq hi) (Fin.zero_le _)] using L.zero_free
    refine ⟨1,one_pos,0,?_⟩
    filter_upwards [h.origin.coordinate j] with x hx
    rw [Pi.sub_apply,←hx,←channel_reads (i:=i) (T:=T)]
    change ‖Complex.exp (L.path (D.a x.1) (b ε t x.1) j x.2) - Complex.exp (L.path (D.a x.1) (b ε 0 x.1) j x.2)‖ ≤ _
    rw [L.free_path_independent _ _ (b ε 0 x.1) _ hf,sub_self,norm_zero]
    positivity
  have ht := ((G.tracks h hR H hu i le_rfl).norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1))
  obtain ⟨hh,hx⟩ := G.gap i hi
  obtain ⟨r,hr,N,hN⟩ := hh.lower hx hj
  refine ⟨r,hr,N+r,?_⟩
  filter_upwards [h.origin.coordinate j,ht,hN.filter_mono (G.zone h hR)] with x hz ht hh
  have he (v) : (R ε v).point x = D.actual bg ε v x := D.scene_point bg B _ x
  have hv : T.re i x - 1 ≤ height i (g x) := by
    have he := (neg_le_of_abs_le ((abs_re_le_norm _).trans ht))
    change -1 ≤ height i (g x) - T.re i x at he
    linarith
  change ‖(g x).1 j - T.Z j x‖ ≤ _
  rw [←hz,norm_sub_rev]
  change ‖((R ε 0).point x).1 j - (g x).1 j‖ ≤ _
  change ‖((R ε 0).point x).1 j - ((R ε t).point x).1 j‖ ≤ Real.exp (N-r*height i ((R ε t).point x)) at hh
  rw [he t] at hh
  exact hh.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hv hr.le]))

end Deck
end Hilbert16.Flags.Layout


