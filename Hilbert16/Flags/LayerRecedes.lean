module

public import Hilbert16.Flags.LayerThick

@[expose] public section

/-! Receding derivatives on the whole active band
including the seam on the top level. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)




variable (v : β → ℝ) (A p : ℝ) (k : ℕ)

variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))

  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
local notation "T" => P.provision bg w U.root φ (d+2)
local notation "X" => P.scene bg T v
local notation "z" => P.atHeight v
local notation "σ" => P.layerShift bg w φ U
local notation "a" => P.adjustment bg w φ U
local notation "r" => TargetFamily.discSize X (d+3)
local notation "K" => P.equation bg w U.root φ

variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
local notation "e" => TargetFamily.part X A p i
local notation "b" => a i (d+2)

local notation "s" => σ i (d+2)
include hg hs hp hi ha hb hv hM hA h₂ hd

lemma Data.layer_on_axis {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) 1) (N : ℕ) :
    ∀ᶠ x in e δ,v x = 0 → ‖iteratedFDeriv ℝ N (s x) (z x)‖ ≤ ‖iteratedDeriv N (along (K x)) (z x).re‖ := by
  have h₀ : e δ ≤ m := TargetFamily.part_le
  rcases (Fin.le_last i).eq_or_lt with rfl|hj
  · obtain ⟨g,hh⟩ := ha.branch hg hs hp.outer.profile hi
    filter_upwards [ha.last_layer hg hs hp hi hb hv h₂ (by linarith : p+3 ≤ (d:ℝ)) δ,
      (Corrects.agrees hg hs hp.outer.profile ha hh).filter_mono h₀] with x hx hh he
    have hpoint : z x = P.u x := by rw [atHeight,he,point_zero]
    have hS := hx.2
    rw [P.layerShift_last,hpoint] at hS ⊢
    rw [ofReal_re,← (hh.agreesAt (d+2)).iteratedDeriv_eq,
      iteratedDeriv_line («s»:=ofReal) («e»:=1) (fun _ => ofRealCLM.hasDerivAt) hS,one_pow,one_mul]
    exact ExpJets.real_complex hS _
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  filter_upwards [hQ.active_height hr hg hs hM hA h₂ he hj] with x hx hu
  exact (hx ((point_im _ _).trans hu)).elim

include hf hk in
theorem Data.layer_recedes : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,N+(1+(k+3)*N) ≤ d+3 → RecedingJets (e δ) 0 N s z := by
  have hd' : p+3 ≤ (d:ℝ) := by linarith
  filter_upwards [TestPath.small_parameters one_pos,ha.thick_jets hg hs hp hi hb hv hM hA h₂ hd hf hk (i:=i),
    ha.layer_data hg hs hp hi hb hv hM hA h₂ hd' hf (i:=i)] with δ hδ ht hD N hN
  have h₀ : e δ ≤ m := TargetFamily.part_le
  let g := fun x => seed (K x) (d+2)
  have hg' : RecedingJets (e δ) 0 N g z := (ha.seed_recedes hg hs hp.outer.profile hi hv N (d+2)).mono h₀
  have hreg := ((hD N 1 (by omega)).mono fun _ h => h.smooth.of_le (m:=N) (by exact_mod_cast Nat.le_succ N))
  have hu : Tendsto (fun x => b x (z x)) (e δ) (𝓝 0) := by
    have hd := (hv.abs.const_mul 2).mono_left h₀
    rw [abs_zero,mul_zero] at hd
    exact squeeze_zero_norm' ((hD 0 1 (by omega)).mono fun _ h => by simpa only [pow_one] using h.value) hd
  have hs' := hg'.value.add hu
  rw [zero_add] at hs'
  refine ⟨(hg'.smooth.and hreg).mono (fun _ h => h.1.add h.2),hs',fun j hj hj' => ?_⟩
  obtain ⟨C,hC,hh⟩ := ht j 1 ((Nat.add_le_add hj' (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj') 1)).trans hN)
  have he := (((ha.vertical hg hs hp.outer.profile hi hv).coeff j).norm.mono_left h₀).add
    ((hg'.jets j hj hj').add ((hv.abs.const_mul C).mono_left h₀))
  simp only [norm_zero,abs_zero,mul_zero,add_zero] at he
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hh,hg'.smooth,hreg,ha.layer_on_axis hg hs hp hi hb hv hM hA h₂ hd hδ j] with x hh hg hb hz
  by_cases hx : v x = 0
  · exact (hz hx).trans (le_add_of_nonneg_right (by positivity))
  have hh := hh hx
  rw [pow_one] at hh
  change ‖iteratedFDeriv ℝ j (g x + b x) (z x)‖ ≤ _
  rw [iteratedFDeriv_add_apply (hg.of_le (by exact_mod_cast hj')) (hb.of_le (by exact_mod_cast hj'))]
  exact ((norm_add_le _ _).trans (add_le_add_right hh _)).trans (le_add_of_nonneg_left (norm_nonneg _))

end Hilbert16.Flags.Layout.ArcCenters


