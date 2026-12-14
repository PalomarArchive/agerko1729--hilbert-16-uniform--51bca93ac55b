module

public import Hilbert16.Flags.DeckNesting
public import Hilbert16.Flags.DeckSmooth

@[expose] public section

/-! Values and almost holomorphic defects on small discs give
two derivatives of the difference from the common seed. -/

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
variable [l.NeBot] {M:ℝ}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (h : D.Draft bg B y d) (u : D.Rows bg B A p d)
  (h' : D.Draft bg (B+1) y d) (u' : D.Rows bg (B+1) A (p+1) d)
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p+4 ≤ (d:ℝ)) (hk : p ≤ (k:ℝ))
local notation "X" => D.sample bg B
local notation "Y" => D.sample bg (B+1)
local notation "b" => TargetFamily.background X
local notation "a" => TargetFamily.anchor X
local notation "z" => TargetFamily.place X
local notation "σ" => (D.row (Fin.last n))
local notation "χ" => D.gates bg ε
local notation "e" => D.active bg B i A p
local notation "F" => (fun x : β × ℂ => D.seed (Prod.fst x))
variable (j : ι)
local notation "g" => component D.seed j
local notation "W" => (fun t => component (D.row t) j)
local notation "G" => (fun x : β × ℂ => W i (Prod.fst x) - g (Prod.fst x))

local notation "r" => (radius k (β:=β))
include hg hs h h' u' hM hA hp hk
variable (hd' : p+5 ≤ (d:ℝ))
include hd'

theorem Draft.edge_cap : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ q,q+1+(k+3)*2 < d →
    ∀ᶠ x in e δ,x.2.im ≠ 0 → JetCap 2 (G x) x.2 (|x.2.im|^q) := by
  have ht := u'.disc_data (i:=i) hg hs h' hM hA (by linarith : 2 ≤ p+1) (by linarith : p+1+4 ≤ (d:ℝ)) j
  obtain ⟨ε,hε,ht⟩ := ((TestPath.small_parameters one_pos).and ht).exists
  have hl : ∀ᶠ x in Ω,|x.2.im| ≤ 1 := (late.height (B:=B) (m:=m)).abs.eventually_le_const (by simp)
  have hw : ∀ᶠ x in Ω,r x ≤ |x.2.im| := hl.mono fun _ hu =>
    (pow_le_pow_of_le_one (abs_nonneg _) hu (by omega : 1 ≤ k+3)).trans_eq (pow_one _)
  filter_upwards [TestPath.small_parameters (half_pos hε.1)] with δ hδ q hq
  have hW : surround (e δ) Prod.snd r ≤ halo m B k := surround.mono_base TargetFamily.part_le
  have hu := h.nest hg hs h' (by linarith [hM.large] : 0 ≤ A) hp hk hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1)) i
  have hD (N : ℕ) (hN : N ≤ 2) := surround.every.mp (hu.eventually (ht N hN (q+1+(k+3)*N)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hN) _).trans_lt hq)))
  have he : e δ ≤ Ω := TargetFamily.part_le
  have hc : ∀ᶠ x in e δ,∀ N ∈ Finset.Iic 2,x.2.im ≠ 0 → ‖iteratedFDeriv ℝ N (G x) x.2‖ ≤ |x.2.im|^q := by
    refine (eventually_all_finset _).mpr fun N hN => ?_
    obtain ⟨C,_,hC⟩ := DiscEstimate.derivative_rate N (k+3) (q+1)
    filter_upwards [hD N (Finset.mem_Iic.mp hN),surround.every.mp ((surround.double («z»:=Prod.snd) hw).filter_mono hW),
      hl.filter_mono he,(late.absorb (Nat.lt_succ_self q) C).filter_mono he] with x hx hU hl ht hv
    refine (hC ⟨abs_pos.mpr hv,hl⟩ fun t hw => (hx t hw).weaken ?_).trans ht
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hU t hw) _) (by norm_num)
  filter_upwards [hc,hD 2 le_rfl] with x hc ht hv
  have hv' := ht x.2 (by rw [dist_self];unfold radius;positivity)
  exact ⟨hv'.smooth.of_le (by norm_num),fun t hh => hc t (Finset.mem_Iic.mpr hh) hv⟩

include u
theorem Draft.blend_cap : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ q,q+10+(k+3)*2 < d →
    ∀ᶠ x in Ω,∀ t,D.protectedAt bg B A p t x → x.2.im ≠ 0 →
      JetCap 2 (component (D.shift bg ε t) j x.1 - g x.1) x.2 ((1+2^3)*|x.2.im|^q) := by
  have ht := ArcCenters.taper_width.eventually (eventually_all.mpr fun i => h.edge_cap hg hs h' u' hM hA hp hk j hd' (i:=i))
  filter_upwards [ht,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε ht he q hq
  have hgate := eventually_all.mpr fun i => eventually_inf_principal.mp (h.gate_cap hg hs u hM hA hp (i:=i) he)
  have hrow := eventually_all.mpr fun i => eventually_inf_principal.mp (ht i (q+9) hq)
  filter_upwards [h.tapers hg hs u hM hA hp he,hrow,hgate,
    (late.height (B:=B) (m:=m)).abs.eventually_le_const (by simp : |(0:ℝ)| < 1)] with x hx hrow hgate hs t hu hv
  exact hx.cap (j:=9) (s:=fun i => W i x.1) ⟨abs_pos.mpr hv,hs⟩ hu
    (fun i hi => hrow i hi hv) (fun i hi ht => hgate i ⟨hi,ht⟩)

end Deck
end Hilbert16.Flags.Layout


