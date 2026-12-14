module

public import Hilbert16.Flags.RayStep

@[expose] public section

/-! Quasianalyticity for per-band normalizations. Every
formally zero coefficient requires arbitrarily high ordered
selections, with no uniformity in the support or the depth. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.TestPath
open Expansion Gluing
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {D : L.TestPath a b A B U p drift} {i : Fin (n+1)} {ε : ℝ}
  {Y : Type} [Zero Y] {R : Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}


variable (D) (W : Fin (n+1) → ℂ → ℂ) (R)

def Selections (W : Fin (n+1) → ℂ → ℂ) (R : Bands Y) : Prop :=
  ∀ i w,w.length+i.val=n → R.admissible w → (∀ e,R.array (w++e) = 0) →
    ∀ N > (0:ℝ),∃ a I,N ≤ a ∧ a ∈ I ∧
      (D.collarData i).collars.Picks (W i) (R.band w) (R.child w) I a ∧
      ∀ s ∈ I,s ≤ a → D.Incoming R i w s

variable {D W R} (h : D.Selections W R) (hW : D.Weights W)
include h hW

theorem Selections.flat (H : D.Node R) (hz : (D.chart R).ZeroAt H) :
    ((D.chart R).level H).Flat := by
  let C := D.chart R
  induction k : C.depth H using Nat.strong_induction_on generalizing H with
  | h d ih =>
    intro N hN
    obtain ⟨a,I,ha,hi,hP,hs⟩ := h H.index H.word H.length H.valid hz N hN
    have step (s) (hs' : s ∈ I) (hsa : s ≤ a)
        (he : (D.collarData H.index).collars.IsolatedAt (W H.index) (R.band H.word) (R.child H.word) s) :
        (C.level H).K.small ((C.level H).child s) ∧ Expansion.Estimate atTop (C.level H).scale (fun u : ℝ => (C.level H).G u) s := by
      rcases H.next_weight hW (hs _ hs' hsa) he with ⟨_,hc,F,J,hf,hr⟩|⟨K,hk,h₁,h₂,h₃,h₄⟩
      · exact ⟨Collars.small_congr (C.level H).K.small_zero (hc (hz _)),hf.decay ⟨_,J.bounded_tail hr⟩⟩
      have hj : C.ZeroAt K := fun e => (h₁ e).trans (hz _)
      have hw := ih (C.depth K) (k ▸ hk) K hj rfl
      exact ⟨Collars.small_congr (h₄.small hw) h₃,h₂.decay hw.bounded⟩
    have hb := hP.ordered hi fun s hs' hsa he => (step s hs' hsa.le he).1
    exact (step a hi le_rfl hb).2.weaken (C.level H).nonneg ha

theorem Selections.zero (hv : R.admissible []) (hz : ∀ w,R.array w = 0)
    (hh : ∀ᶠ z in far (D.zone (Fin.last n)),AnalyticAt ℂ (R.band []) z)
    (hg : D.Growth (Fin.last n) (D.zone (Fin.last n)) (R.band []))
    (hr : AnalyticOnNhd ℝ (fun x : ℝ => R.band [] x) (Ici 0)) :
    ∀ u : ℝ,0 ≤ u → R.band [] u = 0 := by
  obtain ⟨S,X,hS,hhol,hq,hp,hu,hX,hfront,hin⟩ := D.root_setting_drift hh hg
  let H := D.root R hv (Regular.of_hol hh hg)
  have hf : Maximum.FlatRay S.G (D.scale (Fin.last n)) := by
    rw [hS]
    exact h.flat hW H hz
  have he := S.root_zero hhol hq hp hf
    (hu.mono fun _ hu => hu.2.trans (add_le_add_right ((D.band _).δ_small.trans (by norm_num)) _)) hX hfront hin
  have ht : ∀ᶠ u : ℝ in atTop, R.band [] u = 0 := hu.mono fun _ hu => (congrFun hS _).symm.trans (he hu.1)
  exact fun _ hu => Continuation.zero_on_interval isPreconnected_Ici (eventually_ge_atTop 0) hr ht hu


end Hilbert16.Flags.Layout.TestPath
