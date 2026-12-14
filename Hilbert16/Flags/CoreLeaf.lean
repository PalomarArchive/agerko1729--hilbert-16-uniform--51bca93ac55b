module

public import Hilbert16.Flags.ClearedPrefix

@[expose] public section

/-! Isolation also applies when only the terminal coefficient,
and not the whole ordinary input tuple, has a uniform lateral limit. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {Y : Type} {ord : β × ℂ → Y} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {hq : q+1 ≤ n+1}
  [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem Match.leaf_uniform {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {c : ℂ}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.Fits ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hg : ∀ σ, T.Lateral (g ∘ ord) σ c) (hv : Tree.First J D v g d)
    (hμ : ∀ u, μ (down hq u) = ofLex v u) :
    T.Leaf R μ c c (top hq) w d := by
  induction q generalizing w d with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := hv.terminal
      have hs : μ 0 = s := hμ 0
      have hb := hm.budget hl hf hk ho hz
      have hu : ∀ σ, T.Lateral (Moving.child R w s) σ c := by
        intro σ
        rw [hm.child]
        filter_upwards [tiny,hg σ] with ε hε ht
        refine ht.congr' ?_
        exact (ho.mem.filter_mono (inf_le_left.trans (T.collar_zone 0 0 hε))).mono fun x hx => (he (T.point ord x) (hk hx)).symm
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
      have hb := hm.budget hl hf hk ho hz
      subst s
      exact .step _ _ _ hi hb _ ha

theorem Fits.leaf_uniform {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Y → ℂ} {d : ℕ} {c : ℂ}
    (hf : T.Fits ord D le_rfl) (hl : D.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hg : ∀ σ, T.Lateral (g ∘ ord) σ c)
    (hv : Tree.First J D v g d) :
    T.Leaf (T.bands ord J D) (coefficients v) c c (Fin.last n) [] d := by
  refine (T.match_bands D J ord).leaf_uniform hl hf hk ho hg hv ?_
  intro u
  change ofLex v (u.rev.rev) = _
  rw [Fin.rev_rev]


end Hilbert16.Flags.Layout.Moving
