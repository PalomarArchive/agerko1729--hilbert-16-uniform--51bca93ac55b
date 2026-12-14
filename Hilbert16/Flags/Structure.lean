module

public import Hilbert16.Flags.Layout

@[expose] public section

/-!
# Structural data for the paths

The estimates in Lemma 4.12 distinguish a logarithmic cap
within a height block from an exponential tower between blocks.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {α : Type*} {l : Filter α} {x y : α → ℝ}

theorem grows_iterate_exp (hx : Tendsto x l atTop) (k : ℕ) :
    Tendsto (Real.exp^[k] ∘ x) l atTop := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    simpa only [iterate_succ', comp_assoc] using Real.tendsto_exp_atTop.comp ih

theorem Below.iterate (h : Below l x y) (k : ℕ) : Below l (Real.exp^[k] ∘ x) y :=
  (show Below l (Real.exp^[k] ∘ x) x from ⟨k, Eventually.of_forall fun _ => le_rfl⟩).trans h

theorem Below.square (h : Below l x y) (hx : Tendsto x l atTop) :
    Below l (fun a => x a ^ 2) y := by
  have he := (Real.isLittleO_pow_exp_atTop (n := 2)).comp_tendsto hx
  refine Below.trans ?_ h
  exact ⟨1, (eventually_lt he (Real.tendsto_exp_atTop.comp hx)).mono fun _ h => h.le⟩

theorem grows_square (hx : Tendsto x l atTop) : Tendsto (fun a => x a ^ 2) l atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hx

namespace Layout

variable {f : Frame α} {n : ℕ} (L : Layout f l n) {i j k d : Fin (n+1)}

def prev (i : Fin (n+1)) : Fin (n+1) := ⟨i.val-1, by omega⟩

theorem prev_lt (hi : i ≠ 0) : prev i < i := by
  have : i.val ≠ 0 := fun he => hi (Fin.ext he)
  change i.val - 1 < i.val
  omega

theorem le_prev (h : j < i) : j ≤ prev i := by unfold prev; simp only [Fin.le_def]; omega

theorem block_symm (h : L.block i j) : L.block j i := ⟨h.2,h.1⟩

theorem block_trans (h : L.block i j) (h' : L.block j k) : L.block i k :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

def gap (i : Fin (n+1)) := L.anchorLog i - L.anchorLog (prev i)

/-- The chain starting from a node and ending at the first free node. -/
inductive Chain (L : Layout f l n) : Fin (n+1) → Fin (n+1) → ℕ → Prop
  | free {i : Fin (n+1)} (h : ¬ L.dep i) : Chain L i i 0
  | step {i j : Fin (n+1)} {m : ℕ} (h : L.dep i) (c : Chain L (L.child i) j m) :
      Chain L i j (m+1)

theorem chain_exists (i : Fin (n+1)) : ∃ p : Fin (n+1) × ℕ, L.Chain i p.1 p.2 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : L.dep i
    · obtain ⟨⟨j,m⟩, hc⟩ := ih _ (L.child_lt hi)
      exact ⟨(j,m+1), .step hi hc⟩
    · exact ⟨(i,0), .free hi⟩

def root (i : Fin (n+1)) := (L.chain_exists i).choose.1
def depth (i : Fin (n+1)) := (L.chain_exists i).choose.2

theorem chain (i : Fin (n+1)) : L.Chain i (L.root i) (L.depth i) := (L.chain_exists i).choose_spec

theorem Chain.endpoints {L : Layout f l n} {m : ℕ} (c : L.Chain i j m) :
    ¬ L.dep j ∧ j ≤ i ∧ L.block i j ∧ (L.dep i → 0 < m) := by
  induction c with
  | free h => exact ⟨h, le_rfl, (sameHeight_equivalence l).refl _, fun he => (h he).elim⟩
  | step h _ ih =>
    exact ⟨ih.1, ih.2.1.trans (L.child_lt h).le,
      L.block_trans (L.child_block h) ih.2.2.1, fun _ => Nat.succ_pos _⟩

theorem root_le (i : Fin (n+1)) : L.root i ≤ i := (L.chain i).endpoints.2.1

/-- A node is capped when it lies strictly between the lowest
dependent node and its leading child. -/
def Caps (d i : Fin (n+1)) : Prop :=
  L.dep d ∧ i < d ∧ L.child d < i ∧ ∀ j, L.child d ≤ j → j < d → ¬ L.dep j

theorem caps_unique {e} (hd : L.Caps d i) (he : L.Caps e i) : d = e := by
  rcases lt_trichotomy d e with h | h | h
  · exact (he.2.2.2 _ (he.2.2.1.trans hd.2.1).le h hd.1).elim
  · exact h
  · exact (hd.2.2.2 _ (hd.2.2.1.trans he.2.1).le h he.1).elim

def capped (i : Fin (n+1)) : Prop := ∃ d, L.Caps d i

def cap (i : Fin (n+1)) : Fin (n+1) := if h : L.capped i then L.child h.choose else i

theorem cap_eq (hd : L.Caps d i) : L.cap i = L.child d := by
  have h : L.capped i := ⟨d,hd⟩
  rw [cap, dite_eq_left h, L.caps_unique h.choose_spec hd]

theorem cap_spec (hi : L.capped i) :
    L.cap i < i ∧ ¬ L.dep i ∧ ¬ L.dep (prev i) ∧ ¬ L.dep (L.cap i) := by
  obtain ⟨d, hd⟩ := hi
  rw [L.cap_eq hd]
  obtain ⟨_, h, h', hall⟩ := hd
  have hp := prev_lt ((Fin.zero_le _).trans_lt h').ne'
  exact ⟨h', hall _ h'.le h, hall _ (le_prev h') (hp.trans h), hall _ le_rfl (h'.trans h)⟩

theorem caps_range [l.NeBot] (hd : L.dep d) (hp : ¬ L.dep (prev d)) :
    (∀ j, L.child d ≤ j → j < d → ¬ L.dep j) ∧
    ∀ j, L.child d < j → j < d → L.Caps d j := by
  have hh : L.block (L.child d) d := L.block_symm (L.child_block hd)
  have hpd := prev_lt ((Fin.zero_le _).trans_lt (L.child_lt hd)).ne'
  have hpre := L.block_between hh (le_prev (L.child_lt hd)) hpd.le
  have h : ∀ j, L.child d ≤ j → j < d → ¬ L.dep j := by
    intro j hj hj' hdep
    have hb := L.block_trans (L.block_symm (L.block_between hh hj hj'.le)) hpre
    exact (L.free_below hdep hp hb).not_ge (le_prev hj')
  exact ⟨h, fun _ hj hj' => ⟨hd, hj', hj, h⟩⟩

theorem cap_small (hi : L.capped i) : L.gap i =o[l] L.scale (L.cap i) := by
  obtain ⟨d,hd⟩ := hi
  rw [L.cap_eq hd]
  have hfree := hd.2.2.2 _ hd.2.2.1.le hd.2.1
  have hc := L.child_block hd.1
  have hb := L.block_trans hc (L.block_between (L.block_symm hc) hd.2.2.1.le hd.2.1.le)
  have hlog := (L.separated_log hd.1 hfree hb).trans_isBigO (L.log_bigO_child hd.1)
  have hp := prev_lt ((Fin.zero_le _).trans_lt hd.2.2.1).ne'
  refine (bigO_of_eventuallyLE (L.grows_gap hp) ?_).trans_isLittleO hlog
  exact ((L.grows_anchorLog (prev i)).eventually_ge_atTop 0).mono fun _ h => sub_le_self _ h

/-- Every finite tower over the smaller block is negligible
relative to the logarithm of an index in the larger block. -/
theorem between_blocks (hji : j < i) (hb : ¬ L.block i j) {x : α → ℝ}
    (hx : Tendsto x l atTop) (h : Below l x (L.scale j)) : x =o[l] L.anchorLog i := by
  have h' : ¬ Below l (L.scale i) (L.scale j) :=
    fun he => hb ⟨he, Below.of_le (L.ordered hji.le)⟩
  obtain ⟨k, hk⟩ := h.iterate 2
  have hgt := (L.heights _ (L.index i).2 _ (L.index j).2 k).resolve_left h'
  have he : (Real.exp ∘ x) ≤ᶠ[l] L.anchorLog i := by
    filter_upwards [hk, hgt, (L.grows i).eventually_gt_atTop 0] with a ha ha' hp
    exact (Real.le_log_iff_exp_le hp).mpr (ha.trans ha'.le)
  have he' := Real.tendsto_exp_atTop.comp hx
  exact ((log_littleO he').congr_left fun _ => Real.log_exp _).trans_isBigO
    (bigO_of_eventuallyLE he' he)

def tower (j : Fin (n+1)) : α → ℝ :=
  fun a => Real.exp^[L.depth j - 1] (L.scale (L.root j) a ^ 2)

theorem tower_grows (j : Fin (n+1)) : Tendsto (L.tower j) l atTop :=
  grows_iterate_exp (grows_square (L.grows _)) _

theorem tower_small [l.NeBot] (hi : ¬ L.dep i) (hj : L.dep j) (hji : j < i) :
    (fun a => L.tower j a ^ 2) =o[l] L.anchorLog i := by
  have hne : ¬ L.block i j := fun h => hji.not_gt (L.free_below hj hi (L.block_symm h))
  have hb := (L.chain j).endpoints.2.2.1.2
  exact L.between_blocks hji hne (grows_square (L.tower_grows j))
    (((hb.square (L.grows _)).iterate _).square (L.tower_grows j))

theorem background_converges (i : Fin (n+1)) : ∃ b, Tendsto (L.background i) l (𝓝 b) := by
  unfold background
  split_ifs with h
  · exact (L.eqn _ h).converges
  · exact ⟨0, tendsto_const_nhds⟩

/-- Lemma 4.12(4), including the case in which leading terms
cancel before the first nonzero coefficient of the difference. -/
theorem positive_difference [l.NeBot] (hi : L.dep i) (hj : L.dep j) (hji : j < i) :
    ∃ k < i, L.coeff j k < L.coeff i k ∧ ∀ h > k, L.coeff j h = L.coeff i h := by
  let c := fun k => L.coeff i k - L.coeff j k
  let b := L.background i - L.background j
  have hb : ∃ a, Tendsto b l (𝓝 a) := ⟨_, (L.background_converges i).choose_spec.sub
    (L.background_converges j).choose_spec⟩
  let x := L.anchorLog i - L.anchorLog j
  have hx := L.grows_gap hji
  have he : x = (∑ k, c k • L.scale k) + b := by
    simp only [x, b, c, L.relation hi, L.relation hj, sub_smul, Finset.sum_sub_distrib]
    abel
  let S := Finset.univ.filter (fun k => c k ≠ 0)
  have hs : S.Nonempty := by
    by_contra hh
    have hc : ∀ k, c k = 0 := by
      intro k
      by_contra hn
      exact hh ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
    simp only [hc, zero_smul, Finset.sum_const_zero, zero_add] at he
    change Tendsto x l atTop at hx
    rw [he] at hx
    exact not_tendsto_nhds_of_tendsto_atTop hx _ hb.choose_spec
  let k := S.max' hs
  have hkc : c k ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have hle : ∀ h, c h ≠ 0 → h ≤ k := fun h hh =>
    S.le_max' h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
  have hki : k < i := by
    rcases ne_or_eq (L.coeff i k) 0 with h | h
    · exact (L.coeff_le_child h).trans_lt (L.child_lt hi)
    have h' : L.coeff j k ≠ 0 := fun h' => hkc (by simp [c, h, h'])
    exact ((L.coeff_le_child h').trans_lt (L.child_lt hj)).trans hji
  have hr : (x - c k • L.scale k) =o[l] L.scale k := by
    rw [he, ← Finset.sum_erase_add _ _ (Finset.mem_univ k), add_right_comm, add_sub_cancel_right]
    have hs' : (∑ h ∈ Finset.univ.erase k, c h • L.scale h) =o[l] L.scale k := by
      refine IsLittleO.sum fun h hh => ?_
      by_cases hn : c h = 0
      · rw [hn, zero_smul]; exact isLittleO_zero _ _
      · have h' := lt_of_le_of_ne (hle h hn) (Finset.mem_erase.mp hh).1
        exact ((L.order h k).mp h').const_smul_left _
    exact hs'.add (littleO_of_bounded (isBigO_const_of_tendsto hb.choose_spec one_ne_zero)
      (L.grows k))
  refine ⟨k, hki, sub_pos.mp (positive_coefficient hx (L.grows k) hkc hr), ?_⟩
  intro h hh
  by_contra he'
  exact hh.not_ge (hle h (sub_ne_zero.mpr (Ne.symm he')))

end Layout
end Hilbert16.Flags
