module

public import Hilbert16.Transfer.Tree.Lateral
public import Hilbert16.Flags.NearFits

@[expose] public section

/-! Extracting the moving budgets from transitions on
sufficiently small collars. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift} {ord : β × ℂ → Y}
  {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {D : Tree n Y q}
  {S : Support} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1} {t : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma Match.locate_near {b : ℕ} {h : q ≤ n+1} (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.NearFits ord D h)
    (u : List ℝ) (hu : u.length+b=q) :
    ∃ (d : Tree n Y b) (hh : b ≤ n+1), T.Match ord R (w++u) d ∧ d.Legal J ∧ T.NearFits ord d hh := by
  induction u generalizing q w with
  | nil =>
    simp only [List.length_nil,zero_add] at hu
    subst b
    rw [List.append_nil]
    exact ⟨D,h,hm,hl,hf⟩
  | cons t u ih =>
    cases D with
    | pair F => simp at hu
    | step V S H =>
      obtain ⟨d,hh,hm,hl,hf⟩ := ih (hm.next t) (hl.2 t) (hf.2.1 t) (by simp only [List.length_cons] at hu; omega)
      rw [List.append_assoc] at hm
      exact ⟨d,hh,hm,hl,hf⟩

variable [m.NeBot]
lemma Match.near_budget (hm : T.Match ord R w (.step V S H)) (hl : Tree.Legal J (.step V S H))
    (hf : T.NearFits ord (.step V S H) hq) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hz : ∀ s < t, (H s).Null J) : T.Budget R (top hq) w t (Tree.budget S t) := by
  refine ⟨Finset.mem_insert_self _ _,⟨t+1,lt_add_one _,?_⟩,?_,?_,?_,?_⟩
  · filter_upwards [hf.extract hl.1 (lt_add_one t).le] with ε he
    rw [hm.remainder]
    exact he
  · intro hi s _
    rw [hm.child]
    exact ⟨Eventually.of_forall fun x => hm.valid x [s], NearFits.incoming (hf.2.1 s) hi⟩
  · exact fun _ s _ ht => (hm.next s).zero (hz _ ht)
  · intro hi s _
    have h : q = 0 := congrArg Fin.val hi
    subst q
    exact (hm.next s).bounded (hl.2 s) hk ho
  intro hi s _ ht
  have h : q = 0 := congrArg Fin.val hi
  subst q
  exact (hm.next s).terminal_zero hk ho (hz _ ht [])

theorem Match.near_leaf {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {c : ℂ}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.NearFits ord D hq)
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
      have hb := hm.near_budget hl hf hk ho hz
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
      have hb := hm.near_budget hl hf hk ho hz
      subst s
      exact .step _ _ _ hi hb _ ha

theorem NearFits.leaf {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Y → ℂ} {d : ℕ} {c : ℂ}
    (hf : T.NearFits ord D le_rfl) (hl : D.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hg : ∀ σ, T.Lateral (g ∘ ord) σ c)
    (hv : Tree.First J D v g d) :
    T.Leaf (T.bands ord J D) (coefficients v) c c (Fin.last n) [] d := by
  refine (T.match_bands D J ord).near_leaf hl hf hk ho hg hv ?_
  intro u
  change ofLex v (u.rev.rev) = _
  rw [Fin.rev_rev]


theorem Match.near_lateral_leaf {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Bool → Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {y : Y}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.NearFits ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y))
    (hg : ∀ σ,ContinuousAt (g σ) y) (hv : Tree.Lead J D v g d)
    (hμ : ∀ u, μ (down hq u) = ofLex v u) :
    T.Leaf R μ (g true y) (g false y) (top hq) w d := by
  induction q generalizing w d with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := lead_pair hv
      have hs : μ 0 = s := hμ 0
      have hb := hm.near_budget hl hf hk ho hz
      have hu (σ : Bool) : T.Lateral (Moving.child R w s) (if σ then 1 else -1) (g σ y) := by
        rw [hm.child,he]
        exact T.lateral_pair σ ht (hg σ)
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
      have hb := hm.near_budget hl hf hk ho hz
      subst s
      exact .step _ _ _ hi hb _ ha

theorem NearFits.lateral_leaf {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Bool → Y → ℂ} {d : ℕ} {y : Y}
    (hf : T.NearFits ord D le_rfl) (hl : D.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y)) (hg : ∀ σ,ContinuousAt (g σ) y)
    (hv : Tree.Lead J D v g d) :
    T.Leaf (T.bands ord J D) (coefficients v) (g true y) (g false y) (Fin.last n) [] d := by
  refine (T.match_bands D J ord).near_lateral_leaf hl hf hk ho ht hg hv ?_
  intro u
  change ofLex v (u.rev.rev) = _
  rw [Fin.rev_rev]

end Hilbert16.Flags.Layout.Moving
