module

public import Hilbert16.Flags.VelocityFront

@[expose] public section

/-! Current-layer velocities are stable under earlier
implicit solves and yield intrinsic differentiation on
any testing family stable under short perturbations. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace GraphTangent
variable (T : GraphTangent n ι) (L bg)
    {q : ℕ} {J : Set (ι → ℂ)}

def chargeSpeed (h : q+1 ≤ n+1) : Ω :=
  ∑ k,T.row q k * (L.velocityTree bg (0,Pi.single k 1) h (top h)).root

def Charged (C : L.Register bg y) (J : Set (ι→ℂ)) :=
  ∀ (q : ℕ) (h : q+1 ≤ n+1) k,(L.velocityTree bg (0,Pi.single k 1) h (top h)).root ∈ C.panel.uncharged J (q+1)

def Regular (C : L.Register bg y) (J : Set (ι→ℂ)) :=
  AnalyticOnNhd ℂ T.tip J ∧ ∀ q ≤ n,∀ k,T.row q k ∈ C.panel.uncharged J (q+1)

variable {T L bg} {C R : L.Register bg y} {K : Set (ι → ℂ)}

lemma Charged.transfer (h : Charged L bg C J)
    (hc : ∀ k ≤ n+1,C.panel.Transports R.panel J K k) : Charged L bg R K :=
  fun q hq k => (hc _ hq).uncharged (h q hq k)

theorem Regular.speed (h : T.Regular L bg C J) (hc : Charged L bg C J) (hq : q+1 ≤ n+1) :
    T.chargeSpeed L bg hq ∈ C.panel.uncharged J (q+1) :=
  (C.panel.uncharged J _).sum_mem fun k _ =>
    (C.panel.uncharged J _).mul_mem (h.2 _ (by omega) k) (hc _ hq k)

theorem Regular.differentiate (h : T.Regular L bg C J) (hc : Charged L bg C J) (hq : q ≤ n+1)
    (hr : ∀ s (hs : s+1 ≤ n+1) (E : Tree n Y (s+1)),E.root = T.chargeSpeed L bg hs →
      ∀ p ∈ C.edge s,∀ D : Tree n Y (s+1),C.panel.Fits J D → ∃ b,∀ᶠ a in atTop,
        Nonempty (Perturb p.large p.before p.after D E (T.sense L bg (s+1) D.root)
          (fun t => T.sense L bg s (D.next t).root) b a)) :
    C.panel.Differentiates J (T.sense L bg) T.atTip q := by
  apply Panels.differentiate (terminal h.1)
  intro s hs
  have hv : s+1 ≤ n+1 := by omega
  obtain ⟨E,he,hE,hu⟩ := h.speed hc hv
  refine ⟨E,hE,he,T.zero L bg s,?_,hr s hv E hu⟩
  rintro _ ⟨D,hD,rfl⟩
  exact stable (fun k => Panels.uncharged_fields _ _ _ (h.2 s (by omega) k)) hD.root

end GraphTangent
end Hilbert16.Flags.Layout
