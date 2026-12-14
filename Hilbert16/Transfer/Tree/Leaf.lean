module

public import Hilbert16.Transfer.Tree.Match
public import Hilbert16.Realization.Moving.Targets

@[expose] public section

/-! The first populated leaf of a coefficient tree gives
a moving branch with its shift count fixed in advance. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer
variable {q : ℕ} {Y : Type} {ord : β × ℂ → Y} {S : Support}
  {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
variable {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ}
  {D : Tree n Y q} {t : ℝ}
variable {T} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma Match.budget (hm : T.Match ord R w (.step V S H)) (hl : Tree.Legal J (.step V S H))
    (hf : T.Fits ord (.step V S H) hq) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hz : ∀ s < t, (H s).Null J) : T.Budget R (top hq) w t (Tree.budget S t) := by
  refine ⟨Finset.mem_insert_self _ _,⟨t+1,lt_add_one _,?_⟩,?_,?_,?_,?_⟩
  · filter_upwards [tiny] with ε he
    rw [hm.remainder]
    exact hf.extract hl.1 (lt_add_one _).le he
  · intro hi s _
    rw [hm.child]
    have hh := Moving.Fits.rim (hf.2.1 s) hi
    exact ⟨Eventually.of_forall fun x => hm.valid x [s],
      fun k => (hh.growth.restrict (T.later (Nat.zero_le k))).rim hi,
      .of_forall fun _ _ _ he hg hs => T.patch_poles hi he hg (hh.restrict (T.later (Nat.zero_le _))) hs⟩
  · exact fun _ s _ ht => (hm.next s).zero (hz _ ht)
  · intro hi s _
    have h : q = 0 := congrArg Fin.val hi
    subst q
    exact (hm.next s).bounded (hl.2 s) hk ho
  intro hi s _ ht
  have h : q = 0 := congrArg Fin.val hi
  subst q
  exact (hm.next s).terminal_zero hk ho (hz _ ht [])

theorem Match.leaf {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {y : Y}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.Fits ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y))
    (hg : ContinuousAt g y) (hv : Tree.First J D v g d)
    (hμ : ∀ u, μ (down hq u) = ofLex v u) :
    T.Leaf R μ (g y) (g y) (top hq) w d := by
  induction q generalizing w d with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := hv.terminal
      have hs : μ 0 = s := hμ 0
      have hb := hm.budget hl hf hk ho hz
      have hu : ∀ σ, T.Lateral (Moving.child R w s) σ (g y) := by
        intro σ
        rw [hm.child]
        filter_upwards [tiny] with ε hε
        have hl : T.half 0 (T.collar 0 ε) 0 σ ≤ T.points 0 (T.zone 0) := inf_le_left.trans (T.collar_zone 0 0 hε)
        refine ((hg.tendsto.comp ht).mono_left hl).congr' ?_
        exact (ho.mem.filter_mono hl).mono fun x hx => (he (T.point ord x) (hk hx)).symm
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

theorem Fits.leaf {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Y → ℂ} {d : ℕ} {y : Y}
    (hf : T.Fits ord D le_rfl) (hl : D.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y)) (hg : ContinuousAt g y)
    (hv : Tree.First J D v g d) :
    T.Leaf (T.bands ord J D) (coefficients v) (g y) (g y) (Fin.last n) [] d := by
  refine (T.match_bands D J ord).leaf hl hf hk ho ht hg hv ?_
  intro u
  change ofLex v (u.rev.rev) = _
  rw [Fin.rev_rev]

end Hilbert16.Flags.Layout.Moving
