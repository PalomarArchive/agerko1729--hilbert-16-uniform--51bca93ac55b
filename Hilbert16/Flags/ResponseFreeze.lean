module

public import Hilbert16.Flags.ResponseTrack
public import Hilbert16.Flags.ResponseOrders
public import Hilbert16.Flags.FrozenRows

@[expose] public section

/-! A child sees slower growth and each cutoff error is
flat at the scale on which the jump is measured. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (P : Probe (Point n Y))
    (F : Point n Y → ℂ) (H : RowFormula n Y)

abbrev cutSample (j : P.I) := lowerPoint i ∘ P.sample j

structure Lag : Prop where
  growth : ∀ C, Rate P.l (Complex.re ∘ P.z) 0 (fun j => Real.exp (C*(1+((P.point j).1 i).re)))
  defect : ∀ r > 0, ∀ a, ∀ᶠ j in P.l, ∀ v, L.JetDamped i (P.point j) r v → v ≤ Real.exp (-a*(P.z j).re)

structure Sampling : Prop where
  balanced : ∀ᶠ j in P.l, ∀ᶠ w in 𝓝 (P.anchor j), L.Balanced bg (P.sample j w)
  hol : ∀ᶠ j in P.l, AnalyticAt ℂ (cutSample i P j) (P.anchor j)
  levels : ∀ N, Orders P.l (Complex.re ∘ P.z) 0 N P.anchor (cutSample i P)

structure Measured : Prop where
  regular : ∀ N, ∀ᶠ j in P.l, ∃ r C, L.FrozenAt bg i F H N r C (P.point j)
  growth : ∀ N, Rate P.l (Complex.re ∘ P.z) 0 (fun j => jetSize N H.live (lowerPoint i (P.point j)))
  defect : ∀ N a, Rate P.l (Complex.re ∘ P.z) a
    (fun j => jetSize N (H.live-H.frozen (P.point j)) (lowerPoint i (P.point j)))

variable {L bg i P F H}
theorem Measured.reads (h : Measured L bg i P F H) (hs : Sampling L bg i P) :
    ∀ᶠ j in P.l, H.live ∘ cutSample i P j =ᶠ[𝓝 (P.anchor j)] F ∘ P.sample j := by
  filter_upwards [h.regular 0,hs.hol,hs.balanced] with j h hj hb
  obtain ⟨_,_,h⟩ := h
  filter_upwards [hj.continuousAt.eventually h.reads,hb] with w hw hb
  exact (hw _ hb rfl).symm

omit [NormedSpace ℂ Y] in
lemma size_le {N k : ℕ} (hk : k ≤ N) (F : Point n Y → ℂ) (v : Point n Y) :
    ‖iteratedFDeriv ℝ k F v‖ ≤ jetSize N F v :=
  Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j F v‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem Measured.live (h : Measured L bg i P F H) (N : ℕ) :
    Orders P.l (Complex.re ∘ P.z) 0 N (lowerPoint i ∘ P.point) (fun _ => H.live) := by
  refine ⟨(h.regular N).mono fun _ ⟨_,_,h⟩ => h.smooth,fun k hk =>
    (h.growth N).of_le (.of_forall fun _ => (size_le hk ..).trans (le_abs_self _))⟩

variable [IsScalarTower ℝ ℂ Y]

theorem Measured.error (h : Measured L bg i P F H) (a : ℝ) (N : ℕ) :
    Orders P.l (Complex.re ∘ P.z) a N (lowerPoint i ∘ P.point)
      (fun j => H.live - H.frozen (P.point j)) := by
  refine ⟨(h.regular N).mono fun _ ⟨_,_,h⟩ => h.smooth.sub h.hol.restrictScalars.contDiffAt,fun k hk =>
    (h.defect N a).of_le (.of_forall fun _ => (size_le hk ..).trans (le_abs_self _))⟩

theorem Measured.jets (h : Measured L bg i P F H) (hs : Sampling L bg i P) :
    P.Jets (fun j => F ∘ P.sample j) := by
  have he := h.reads hs
  have hu (N : ℕ) := ((h.live N).comp (x := P.anchor) (f := cutSample i P) P.large (hs.levels N)).congr he
  refine Probe.Jets.of_hol (fun N => (hu N).smooth) (fun N => (hu N).bound N le_rfl) fun N => ?_
  have hf := (h.regular 0).mono fun _ ⟨_,_,ht⟩ => ht.hol
  refine ⟨fun j => H.frozen (P.point j) ∘ cutSample i P j,
    (hf.and hs.hol).mono fun _ hh => hh.1.comp_of_eq hh.2 rfl,fun a => ?_⟩
  have ht := (h.error a (N+1)).comp (x := P.anchor) (f := cutSample i P) P.large (hs.levels (N+1))
  exact (ht.congr (he.mono fun _ he => he.sub .rfl)).bound (N+1) le_rfl


end Hilbert16.Flags.Response
