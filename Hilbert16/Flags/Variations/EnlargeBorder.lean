module

public import Hilbert16.Flags.Variations.SingleBorder
public import Hilbert16.Flags.Variations.RecoveredPlace
public import Hilbert16.Flags.Variations.Retarget
public import Hilbert16.Flags.Variations.RimShift

@[expose] public section

/-! Enlarge a border by allowing a high-order displacement in
any of the ordinary coordinates. Its image is still controlled
by a single family, so all jet and cutoff constants are uniform. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
attribute [local irreducible] sampleBorder

variable {e : Filter (Point n (ι→ℂ))}
include hc

theorem SingleBorder.enlarge (h : L.SingleBorder y bg i side e) :
    ∃ k : ℕ,∃ r : Filter X,L.SingleBorder y bg i side r ∧
      ∀ s ∈ r,∀ᶠ w in e,∀ a : Y,‖a-w.2‖ ≤ |(recoveredPlace w).im|^k → L.rebuild bg (w.1,a) ∈ s := by
  obtain ⟨γ,u,d,B,C,p,P,Q,h,ht,hp,he⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt p
  let K := max k d
  let π := (Prod.fst : γ × Y → γ)
  have hπ : Tendsto π (comap π u) u := tendsto_comap
  let R := P.reindex hπ
  let a := fun z : γ × Y => if ‖z.2-R.ord z‖ ≤ |(R.place z).im|^(K+3) then z.2 else R.ord z
  let T := R.retarget bg a
  have hw : ∀ᶠ z in comap π u,‖a z-R.ord z‖ ≤ |(R.place z).im|^(K+3) := by
    refine .of_forall fun z => ?_
    unfold a
    split_ifs with hh
    · exact hh
    rw [sub_self,norm_zero];positivity
  obtain ⟨hT,ht',hR,hv⟩ := (h.pull_border hπ).retarget hc (TargetFamily.receding_pull ht hπ) (le_max_right k d) hw
  obtain ⟨S⟩ := (h.pull_border hπ).attains (TargetFamily.receding_pull ht hπ) hc.analytic hc.symm univ_mem
  have hu : R.border p i side ≤ T.border (p+1) i side := by
    cases side
    · exact hR.joints S i
    exact hR.rims hc S hT ht' hp (hk.le.trans (by exact_mod_cast le_max_left k d)) i
  let r := map T.point (T.border (p+1) i side)
  refine ⟨K+3,r,hT.single ht' (hp.trans (lt_add_one p).le) i side,fun s hs => ?_⟩
  have h₁ : ∀ᶠ z in comap π (P.border p i side),L.rebuild bg ((R.point z).1,a z) ∈ s := by
    have h₀ : ∀ᶠ z in T.border (p+1) i side,T.point z ∈ s := hs
    have h₂ : comap π (P.border p i side) ≤ R.border p i side := P.border_comap π p i side
    filter_upwards [h₀.filter_mono (h₂.trans hu),hv.filter_mono (comap_mono (P.border_le ..))] with z hz he
    exact he ▸ hz
  apply Eventually.filter_mono he
  apply eventually_map.mpr
  filter_upwards [eventually_comap.mp h₁,h.border_place hc ht hp i side] with z hz he v hv
  have ha : a (z,v) = v := by
    apply ite_eq_left
    rwa [he] at hv
  have h₀ := hz (z,v) rfl
  rwa [ha] at h₀

variable {w z : β → Point n (ι→ℂ)}

theorem SingleBorder.displaced (h : L.SingleBorder y bg i side (map w m))
    (hw : ∀ k : ℕ,∀ᶠ x in m,‖(z x).2-(w x).2‖ ≤ |(recoveredPlace (w x)).im|^k)
    (he : ∀ᶠ x in m,L.Balanced bg (z x) ∧ ∀ j,¬L.dep j → (w x).1 j=(z x).1 j) :
    L.SingleBorder y bg i side (map z m) := by
  obtain ⟨k,r,hr,hs⟩ := h.enlarge hc
  refine hr.mono fun s hv => ?_
  change ∀ᶠ x in m,z x ∈ s
  filter_upwards [eventually_map.mp (hs _ hv),hw k,he] with x ht hu he
  have ha : L.rebuild bg ((w x).1,(z x).2) = z x :=
    (L.rebuild_balanced _ _).unique he.1 rfl (fun j hj => (L.regenerated_free bg hj _).trans (he.2 j hj))
  rw [← ha];exact ht _ hu

end Hilbert16.Flags.Layout

