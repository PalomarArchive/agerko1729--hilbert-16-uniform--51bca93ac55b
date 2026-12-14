module

public import Hilbert16.Flags.SideAverage

@[expose] public section

/-! Nested portions of a band used after deleting formally
zero parents. At full depth the active band is the entire zone.
At lower depths it contains the part outside a smaller contour
of the immediate successor. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {δ ε : ℝ}

def active (i : Fin (n+1)) (δ : ℝ) (x : β) :=
  {z ∈ T.zone i x | ∀ j, i < j → z ∉ T.core j δ x}

@[simp] lemma active_last (δ) : T.active (Fin.last n) δ = T.zone (Fin.last n) := by
  ext x z
  exact ⟨And.left,fun hz => ⟨hz,fun _ hj => ((Fin.le_last _).not_gt hj).elim⟩⟩

lemma active_zone (i δ k) : T.points k (T.active i δ) ≤ T.points k (T.zone i) :=
  T.points_le le_rfl ((T.here _ _).mono fun _ h => h.1.1)

lemma active_mono (i k) (he : ε ∈ Ioc (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1) (h : ε ≤ δ) :
    T.points k (T.active i ε) ≤ T.points k (T.active i δ) :=
  T.points_le le_rfl ((T.here _ _).mono fun x hx =>
    ⟨hx.1.1,fun j hj hz => hx.1.2 j hj ((T.D x.1).core_antitone hd he h hz)⟩)

lemma outside_higher (x : β × ℂ) (h : i ≤ j) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hz : x.2 ∉ T.core i δ x.1) : x.2 ∉ T.core j δ x.1 := by
  rcases h.eq_or_lt with rfl|h
  · exact hz
  intro hj
  exact hz ((T.D x.1).core_antitone ⟨one_pos,le_rfl⟩ hd hd.2
    ((T.D x.1).core_nested h ((T.D x.1).core_sector _ hd hj)))

lemma fringe_active (i k) (hd : δ ∈ Ioc (0:ℝ) 1) :
    T.points k (T.fringe i δ) ≤ T.points k (T.active (prev i) δ) := by
  refine T.points_le le_rfl ((T.here _ _).mono fun x hx => ⟨hx.1.1,fun j hj => T.outside_higher x ?_ hd hx.1.2⟩)
  change i.val-1 < j.val at hj
  omega

lemma active_fringe (hi : i ≠ 0) (δ k) : T.points k (T.active (prev i) δ) ≤ T.points k (T.fringe i δ) :=
  T.points_le le_rfl ((T.here _ _).mono fun _ hx => ⟨hx.1.1,hx.1.2 _ (prev_lt hi)⟩)

lemma active_annulus (i k) (hd : δ ∈ Ioc (0:ℝ) 1) :
    T.points k (T.active i δ) ≤ T.points k (T.annulus i) := by
  by_cases h : i = Fin.last n
  · simp [h]
  have hp : i.val < n := by have hh := (Fin.le_last i).lt_of_ne h; exact hh
  let j : Fin (n+1) := ⟨i.val+1,by omega⟩
  have hj : j ≠ 0 := by intro he; have hv := congrArg Fin.val he; simp [j] at hv
  exact (T.active_fringe hj δ k).trans ((T.fringe_rim j k hd).trans (T.rim_annulus j k))

lemma flank_active (i k) (hd : δ ∈ Ioc (0:ℝ) 1) : T.flank i k ≤ T.points k (T.active i δ) := by
  have hl := T.flank_le i k
  refine le_inf (hl.trans inf_le_left) (le_principal_iff.mpr ?_)
  filter_upwards [(T.here _ _).filter_mono hl,T.flank_out i k hd] with x hx he
  exact ⟨⟨hx.1,fun j hj => T.outside_higher x hj.le hd he⟩,hx.2⟩

lemma flank_child_active [m.NeBot] (i k) (hd : δ ∈ Ioc (0:ℝ) 1) :
    T.flank i k ≤ T.points k (T.active (prev i) δ) := by
  refine le_trans ?_ (T.fringe_active i k hd)
  have hl := (T.flank_le i k).trans (T.zone_le (show prev i ≤ i from Nat.sub_le _ _) k)
  refine le_inf (hl.trans inf_le_left) (le_principal_iff.mpr ?_)
  filter_upwards [(T.here _ _).filter_mono hl,T.flank_out i k hd] with x hx he
  exact ⟨⟨hx.1,he⟩,hx.2⟩

lemma collar_active_of [m.NeBot] (hj : j ≤ i) (hi : i.val ≤ j.val+1) (k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (he : ε ∈ Ioc (0:ℝ) (δ/2)) : T.points k (T.collar i ε) ≤ T.points k (T.active j δ) := by
  have ht := (T.collar_zone i k ⟨he.1,by linarith [he.2,hd.2]⟩).trans (T.zone_le hj k)
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _,(T.here _ _).filter_mono ht] with x hx hu
  exact ⟨hu.1,fun a ha => (T.D x.1).collar_outside (by omega) hd he.2 hx.1⟩

lemma collar_active [m.NeBot] (i k) (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), T.points k (T.collar i ε) ≤ T.points k (T.active i δ) :=
  (TestPath.small_parameters (half_pos hd.1)).mono fun _ he => T.collar_active_of le_rfl (by omega) k hd he

lemma collar_child_active [m.NeBot] (i k) (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), T.points k (T.collar i ε) ≤ T.points k (T.active (prev i) δ) :=
  (TestPath.small_parameters (half_pos hd.1)).mono fun _ he =>
    T.collar_active_of (show prev i ≤ i from Nat.sub_le _ _) (by change i.val ≤ i.val-1+1; omega) k hd he

end Hilbert16.Flags.Layout.Moving
