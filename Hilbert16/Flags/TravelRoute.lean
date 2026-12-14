module

public import Hilbert16.Flags.TravelCut

@[expose] public section

/-! Recovery of the first coefficient after arbitrary bandwise changes of input. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}


variable {T W X} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [m.NeBot]

omit [NormedSpace ℂ Y] in
theorem sides_of_travel {y : Y} {g : Bool → Y → ℂ}
    (he : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).1 0 = T.Z 0 x)
    (ht : Tendsto (fun x => (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 y))
    (hg : ∀ σ,ContinuousAt (g σ) y) (σ : Bool) :
    T.Lateral ((Tree.pair g).root ∘ X 0) (if σ then 1 else -1) (g σ y) := by
  have hh := T.lateral_pair σ ht (hg σ)
  filter_upwards [hh,tiny] with ε hh hε
  refine hh.congr' ?_
  filter_upwards [he.filter_mono (inf_le_left.trans (T.collar_zone 0 0 hε))] with x hx
  change g (decide (0 ≤ (T.Z 0 x).im)) (X 0 x).2 = g (decide (0 ≤ ((X 0 x).1 0).im)) (X 0 x).2
  rw [hx]

theorem Reads.route {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Bool → Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {y : Y}
    (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hc : T.Similar W)
    (hg : ∀ σ : Bool,T.Lateral ((Tree.pair g).root ∘ X 0) (if σ then 1 else -1) (g σ y)) (hv : Tree.Lead J D v g d)
    (hμ : ∀ u, μ (down hq u) = ofLex v u) :
    T.Route W R μ (g true y) (g false y) (top hq) w d := by
  induction q generalizing w d with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := lead_pair hv
      have hs : μ 0 = s := hμ 0
      have hb := hm.cut hl hf hk ho hc hz
      have hu (σ : Bool) : T.Lateral (Moving.child R w s) (if σ then 1 else -1) (g σ y) := by
        rw [hm.child,he]
        exact hg σ
      subst s
      exact .terminal _ _ hb (hu true) (hu false)
  | succ q ih =>
    cases hv with
    | @step j V H S s v F e hz hv =>
      have hi : top hq ≠ 0 := by intro h; have h := congrArg Fin.val h; change q+1=0 at h; omega
      have hs : μ (top hq) = s := by simpa [down_zero,Exponent.cons] using hμ 0
      have hu : ∀ u : Fin (q+1), μ (down ((Nat.le_succ _).trans hq) u) = ofLex v u := by
        intro u
        simpa [down_succ,Exponent.cons] using hμ u.succ
      have ha := ih (hm.next s) (hl.2 s) (hf.2.1 s) hv hu
      have hb := hm.cut hl hf hk ho hc hz
      subst s
      exact .step _ _ _ hi hb _ ha

theorem Travel.route {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Bool → Y → ℂ} {d : ℕ} {y : Y}
    (hf : T.Travel W X D le_rfl) (hl : D.Legal J) (hk : K ⊆ J) (ho : T.Endpoints X K)
    (hc : T.Similar W) (hg : ∀ σ : Bool,T.Lateral ((Tree.pair g).root ∘ X 0) (if σ then 1 else -1) (g σ y))
    (hv : Tree.Lead J D v g d) :
    T.Route W (journey X J D) (coefficients v) (g true y) (g false y) (Fin.last n) [] d := by
  refine (reads_journey X J D).route hl hf hk ho hc hg hv ?_
  intro u
  change ofLex v (u.rev.rev) = _
  rw [Fin.rev_rev]



end Hilbert16.Flags.Layout.Moving
