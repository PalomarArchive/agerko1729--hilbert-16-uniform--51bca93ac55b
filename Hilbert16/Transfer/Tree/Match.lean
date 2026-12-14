module

public import Hilbert16.Transfer.Tree.First

@[expose] public section

/-! Locate a subtree below a word of the common array. -/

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

structure Match (ord : β × ℂ → Y) (R : β → TestPath.Bands (J → ℂ)) (w : List ℝ) (D : Tree n Y q) : Prop where
  valid : ∀ x u, (R x).admissible (w++u)
  rows : ∀ u, raw R (w++u) = T.eval ord (D.rows u)
  array : ∀ x u y, (R x).array (w++u) y = D.marked u y

lemma match_bands (D : Tree n Y q) (J : Set Y) (ord : β × ℂ → Y) :
    T.Match ord (T.bands ord J D) [] D := ⟨fun _ _ => trivial,fun _ => rfl,fun _ _ _ => rfl⟩

variable {T}

lemma Match.root (h : T.Match ord R w D) : raw R w = T.eval ord D.root := by
  simpa only [List.append_nil,Tree.rows] using h.rows []

lemma Match.next (h : T.Match ord R w (.step V S H)) (t : ℝ) : T.Match ord R (w++[t]) (H t) := by
  refine ⟨fun x u => ?_, fun u => ?_,fun x u y => ?_⟩
  · rw [List.append_assoc]; exact h.valid x (t::u)
  · rw [List.append_assoc]; exact h.rows (t::u)
  rw [List.append_assoc]; exact h.array x (t::u) y

lemma Match.child (h : T.Match ord R w (.step V S H)) (t) :
    Moving.child R w t = T.eval ord (H t).root := (h.next t).root

lemma Match.zero (h : T.Match ord R w D) (hz : D.Null J) : ZeroAt (m := m) R w :=
  Eventually.of_forall fun x u => funext fun y => (h.array x u y).trans (Tree.marked_eq_zero.mpr (hz _ _ y.2))

lemma Match.remainder (h : T.Match ord R w (.step V S H)) (i : Fin (n+1)) (I : Finset ℝ) :
    (T.collars i 0).remainder (raw R w) (Moving.child R w) I =
      T.eval ord V - T.partialSum ord i I H := by
  unfold Expansion.Collars.remainder
  simp only [h.root,h.child]
  rfl

lemma tiny : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 from one_pos)).filter_mono
    nhdsWithin_le_nhds] with ε h₁ h₂ using ⟨h₁,h₂.le⟩

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma Match.locate {b : ℕ} {h : q ≤ n+1} (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.Fits ord D h)
    (u : List ℝ) (hu : u.length+b=q) :
    ∃ (d : Tree n Y b) (hh : b ≤ n+1), T.Match ord R (w++u) d ∧ d.Legal J ∧ T.Fits ord d hh := by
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

lemma Match.bounded {D : Tree n Y 0} (hm : T.Match ord R w D) (hl : D.Legal J) (hk : K ⊆ J)
    (ho : T.OnBand ord K 0) : ∀ᶠ ε in 𝓝[>] 0, ∃ C, ∀ᶠ x in T.points 0 (T.collar 0 ε),
      ‖raw R w x‖ ≤ Real.exp C := by
  cases D with
  | pair F =>
    have h (σ) : ContinuousOn (fun y => ‖F σ y‖) K := fun y hy => (hl σ y (hk hy)).continuousAt.norm.continuousWithinAt
    choose c hc using fun σ => (ho.compact.image_of_continuousOn (h σ)).bddAbove
    let C := max (c false) (c true)
    have hC (σ) (y : Y) (hy : y ∈ K) : ‖F σ y‖ ≤ C :=
      (hc σ (mem_image_of_mem _ hy)).trans (by cases σ <;> simp [C])
    rw [hm.root]
    filter_upwards [tiny] with ε he
    refine ⟨C,?_⟩
    filter_upwards [ho.mem.filter_mono (T.collar_zone 0 0 he)] with x hx
    exact (hC _ _ hx).trans (by linarith [Real.add_one_le_exp C])

lemma Match.terminal_zero {D : Tree n Y 0} (hm : T.Match ord R w D) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hz : ∀ y ∈ J, ∀ σ,D.sideArray σ [] y = 0) : ∀ᶠ ε in 𝓝[>] 0,
      (fun _ => (0:ℂ)) =ᶠ[T.points 0 (T.collar 0 ε)] raw R w := by
  cases D
  rw [hm.root]
  filter_upwards [tiny] with ε he
  filter_upwards [ho.mem.filter_mono (T.collar_zone 0 0 he)] with x hx
  exact (hz _ (hk hx) _).symm

end Hilbert16.Flags.Layout.Moving
