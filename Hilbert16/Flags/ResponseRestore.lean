module

public import Hilbert16.Flags.ResponseRoot
public import Hilbert16.Flags.ResponseFreeze

@[expose] public section

/-! A smooth trial can replace the holomorphic trial when it
admits holomorphic representatives of arbitrary accuracy. These
may change with the derivative order and the desired accuracy. -/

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


def Probe.budget (P : Probe V) (a : ℝ) : Indexed.Budget P.l :=
  ⟨Complex.re ∘ P.z,P.large,a⟩

theorem Probe.Jets.of_proxy {P : Probe V} {G : P.I → ℂ → ℂ}
    (h : ∀ n a,0 < a → Proxy (P.budget a) n P.anchor G) : P.Jets G := by
  have hs := fun n => (h n 1 zero_lt_one).live
  refine ⟨fun k => (hs k).smooth,fun k => (hs k).bound k le_rfl,fun k a => ?_⟩
  obtain ⟨E,_,ha,ht⟩ := h (k+1) (max 1 a) (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  have hb := (ht.gap.bound (k+1) le_rfl).weaken (le_max_right 1 a)
  refine hb.of_le ?_
  filter_upwards [(hs (k+1)).smooth,ha] with i hi hv
  rw [Nat.cast_succ] at hi
  exact axis_defect hi hv norm_one

variable {P L bg i F H} [IsScalarTower ℝ ℂ Y]

theorem Measured.proxy (h : Measured L bg i P F H) (N : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    Proxy (P.budget a) N (lowerPoint i ∘ P.point) (fun _ => H.live) := by
  let g := fun j => H.frozen (P.point j)
  have hv : Twin (P.budget a) N (lowerPoint i ∘ P.point) (fun _ => H.live) g :=
    Twin.of_gap ha (h.live N) (h.error a N)
  exact Proxy.of_twin hv ((h.regular N).mono fun _ ⟨_,_,ht⟩ => ht.hol)
    ((h.regular N).mono fun _ ⟨_,_,ht⟩ => ht.agrees.symm)

theorem Measured.restored (h : Measured L bg i P F H)
    (hb : ∀ᶠ j in P.l, ∀ᶠ w in 𝓝 (P.anchor j),L.Balanced bg (P.sample j w))
    (hs : ∀ N a,0 < a → Proxy (P.budget a) N P.anchor (cutSample i P)) :
    P.Jets (fun j => F ∘ P.sample j) := by
  apply Probe.Jets.of_proxy
  intro N a ha
  have hh := hs N a ha
  apply ((h.proxy N a ha.le).comp (f := cutSample i P) (x := P.anchor) hh).congr
  filter_upwards [h.regular N,hh.live.smooth,hb] with j hj ht hb
  obtain ⟨_,_,hj⟩ := hj
  filter_upwards [ht.continuousAt.eventually hj.reads,hb] with w hw hb
  exact (hw _ hb rfl).symm


end Hilbert16.Flags.Response
