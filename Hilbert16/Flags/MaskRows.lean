module

public import Hilbert16.Flags.MaskWeights
public import Hilbert16.Flags.MaskFormula

@[expose] public section

/-! The fixed-formula comparisons are equivalent to
the original cutoff estimates when evaluated on a family
of balanced inputs, with the same live and frozen formulas. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι : Type} {l : Filter ι}

open Layout Transfer
open scoped Classical
variable {α Y : Type} {m : Filter α} {f : Frame α} {n N : ℕ}
    (L : Layout f m n) (i : Fin (n+1)) (z : ι → Point n Y) (t : ι → ℂ)

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y}

def samples (bg : Fin (n+1) → Y → ℂ) (F : Point n Y → ℂ) (S : RowFormula n Y) (l : Filter ι) :=
  ∀ N,∃ r > 0,∃ C,∀ᶠ a in l,L.FrozenAt bg i F S N r (jetPrice i (z a) (t a) C) (z a)

def reads (bg : Fin (n+1) → Y → ℂ) (F : Point n Y → ℂ) (S : RowFormula n Y) (l : Filter ι) :=
  ∀ᶠ a in l,∀ᶠ w in 𝓝 (lowerPoint i (z a)),∀ v,L.Balanced bg v → lowerPoint i v = w → F v = S.live w

variable {L i z t} (H : Site L i z t l)
local notation "x" => lowerPoint i ∘ z
local notation "G" => (fun _ => S.live)
local notation "Q" => S.frozen ∘ z
include H

theorem Site.formula (h : samples L i z t bg F S l) : H.masks.Formula (x) G (Q) := by
  obtain ⟨r,hr,C,h₀⟩ := h 0
  refine ⟨fun n => ?_,h₀.mono (fun _ h => h.hol),h₀.mono (fun _ h => h.agrees.symm)⟩
  obtain ⟨r,hr,C,hf⟩ := h n
  have hv : Rate H.masks.test H.masks.U 0 ((size n G (x)) ∘ Prod.fst) := by
    apply H.masks.moderate.mpr
    refine ⟨C,?_⟩
    filter_upwards [hf,H.cover C] with a ha hc
    rw [Real.norm_of_nonneg (maskSize_nonneg ..)]
    have hd := ha.growth
    rw [jetPrice_mul hc.nonneg] at hd
    exact hd
  refine H.masks.pair_iff.mpr ⟨H.masks.exp_iff.mpr (Orders.of_total ?_ hv),
    hf.mono (fun _ h => h.hol.restrictScalars.contDiffAt),r,hr,hf.mono (fun _ h => (H.damped ..).mpr h.error)⟩
  exact H.masks.fst.eventually (hf.mono fun _ h => h.smooth)

omit [IsScalarTower ℝ ℂ Y] in
theorem Site.restore (hv : H.masks.Formula (x) G (Q)) (he : reads L i z bg F S l) :
    samples L i z t bg F S l := by
  intro N
  obtain ⟨h,_,r,hr,hg⟩ := H.masks.pair_iff.mp (hv.pair N)
  have ht := (H.masks.exp_iff.mp h).total H.masks.rises
  obtain ⟨C,hC⟩ := (H.masks.moderate (v := size N G (x))).mp ht
  refine ⟨r,hr,C,?_⟩
  filter_upwards [he,h.regular,hv.hol,hv.agree,hC,H.cover C,hg] with a he ha ht hv hc hb hg
  refine ⟨he,ha,ht,hv.symm,?_,(H.damped ..).mp hg⟩
  rw [jetPrice_mul hb.nonneg]
  exact (le_abs_self _).trans hc

theorem Site.equivalent : samples L i z t bg F S l ↔ H.masks.Formula (x) G (Q) ∧ reads L i z bg F S l := by
  constructor
  · intro h
    obtain ⟨_,_,_,h₀⟩ := h 0
    exact ⟨H.formula h,h₀.mono fun _ h => h.reads⟩
  exact fun h => H.restore h.1 h.2


end Hilbert16.Flags.Response
