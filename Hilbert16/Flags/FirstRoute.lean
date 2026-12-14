module

public import Hilbert16.Flags.TravelExclude
public import Hilbert16.Flags.ActiveNull

@[expose] public section

/-! A first coefficient with a shared terminal limit. -/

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


lemma products_null (i : Fin (n+1)) : products W 0 i = 1 := by
  funext x; simp [products,weight]

variable {T X W} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem Reads.first_route {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {c : ℂ}
    (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq)
    (hk : K ⊆ J) (ho : T.Endpoints X K)
    (hc : T.Similar W) (hg : Tendsto (fun x => g (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) (hv : Tree.First J D v g d)
    (hμ : ∀ u, μ (down hq u) = ofLex v u) :
    T.Route W R μ c c (top hq) w d := by
  induction q generalizing w d with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := hv.terminal
      have hs : μ 0 = s := hμ 0
      have hb := hm.cut hl hf hk ho hc hz
      have hu : ∀ σ, T.Lateral (Moving.child R w s) σ c := by
        intro σ
        rw [hm.child]
        filter_upwards [tiny] with ε hε
        refine (hg.mono_left (inf_le_left.trans (T.collar_zone 0 0 hε))).congr' ?_
        exact (ho.mem.filter_mono (inf_le_left.trans (T.collar_zone 0 0 hε))).mono fun x hx => (he (X 0 x) (hk hx)).symm
      subst s
      exact .terminal _ _ hb (hu _) (hu _)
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



end Hilbert16.Flags.Layout.Moving
