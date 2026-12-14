module

public import Hilbert16.Transfer.Tree.Leaf
public import Hilbert16.Realization.Moving.Targets

@[expose] public section

/-! Lateral limits of a coefficient pair along the two terminal collars. -/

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

omit [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma terminal_sign (T : L.Moving m A B U p drift) (σ : Bool) (he : ε ∈ Ioc (0:ℝ) (1/2)) :
    ∀ᶠ x in T.half 0 (T.collar 0 ε) 0 (if σ then 1 else -1), Tree.sign (T.point ord x) = σ := by
  apply eventually_inf_principal.mpr
  filter_upwards [T.here _ _] with x hx hs
  have h₀ := ((T.D x.1).logRate 0).fast ((T.back _ _).le.trans hx.2)
  have ha : |T.angle 0 x| ≤ Real.pi/2 := hx.1.2.1
  have hn : T.angle 0 x ≠ 0 := by
    intro hv
    have h := hx.1.2.2.2
    change L.rate (T.a x.1) (T.b x.1) 0 x.2.re * Real.cos (T.angle 0 x) ≤ _ at h
    change 1 ≤ L.rate (T.a x.1) (T.b x.1) 0 x.2.re at h₀
    rw [hv,Real.cos_zero,mul_one] at h
    linarith [he.2]
  have hm : (T.Z 0 x).im = Real.exp (L.path (T.a x.1) (T.b x.1) 0 x.2).re * Real.sin (T.angle 0 x) :=
    Complex.exp_im _
  change 0 ≤ (if σ then 1 else -1) * T.angle 0 x at hs
  change decide (0 ≤ (T.Z 0 x).im) = σ
  rw [hm]
  cases σ
  · have ht : T.angle 0 x < 0 := lt_of_le_of_ne (by simpa using hs) hn
    have hp := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht) (by linarith [neg_le_abs (T.angle 0 x),Real.pi_pos])
    rw [Real.sin_neg] at hp
    simp only [decide_eq_false_iff_not,not_le]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_pos.mp hp)
  have ht : 0 < T.angle 0 x := lt_of_le_of_ne (by simpa using hs) (Ne.symm hn)
  exact decide_eq_true (mul_nonneg (Real.exp_pos _).le (Real.sin_pos_of_pos_of_lt_pi ht
    (by linarith [le_abs_self (T.angle 0 x),Real.pi_pos])).le)

omit [NormedSpace ℂ Y] in
lemma lateral_pair (T : L.Moving m A B U p drift) (σ : Bool) {g : Bool → Y → ℂ} {y : Y}
    (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y)) (hg : ContinuousAt (g σ) y) :
    T.Lateral (T.eval ord (Tree.pair g).root) (if σ then 1 else -1) (g σ y) := by
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/2),tiny] with ε he hv
  refine ((hg.tendsto.comp ht).mono_left (inf_le_left.trans (T.collar_zone 0 0 hv))).congr' ?_
  exact (T.terminal_sign (ord := ord) σ he).mono fun x hx => congrArg (fun u => g u (ord x)) hx.symm

omit [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma lead_pair {D : Tree n Y 0} {v : Exponent 0} {g : Bool → Y → ℂ} {d : ℕ}
    (h : Tree.Lead J D v g d) : D = .pair g ∧ d = 0 := by cases h; exact ⟨rfl,rfl⟩

theorem Match.lateral_leaf {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Bool → Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {y : Y}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.Fits ord D hq)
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
      have hb := hm.budget hl hf hk ho hz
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
      have hb := hm.budget hl hf hk ho hz
      subst s
      exact .step _ _ _ hi hb _ ha

theorem Fits.lateral_leaf {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Bool → Y → ℂ} {d : ℕ} {y : Y}
    (hf : T.Fits ord D le_rfl) (hl : D.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y)) (hg : ∀ σ,ContinuousAt (g σ) y)
    (hv : Tree.Lead J D v g d) :
    T.Leaf (T.bands ord J D) (coefficients v) (g true y) (g false y) (Fin.last n) [] d := by
  refine (T.match_bands D J ord).lateral_leaf hl hf hk ho ht hg hv ?_
  intro u
  change ofLex v (u.rev.rev) = _
  rw [Fin.rev_rev]

end Hilbert16.Flags.Layout.Moving
