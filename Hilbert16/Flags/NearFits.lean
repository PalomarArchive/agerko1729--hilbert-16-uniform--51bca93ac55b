module

public import Hilbert16.Flags.ActivePatch

@[expose] public section

/-! Each fixed cutoff determines an interval of collar widths.
The stage at a node is independent of the cutoff. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift) {ord : β × ℂ → Y}
  {i : Fin (n+1)} {F : β × ℂ → ℂ} {d : ℝ}

def narrow (i : Fin (n+1)) (k : ℕ) : Filter (β × ℂ) where
  sets := {s | ∀ᶠ ε in 𝓝[>] (0:ℝ), s ∈ T.points k (T.collar i ε)}
  univ_sets := by
    change ∀ᶠ ε in 𝓝[>] (0:ℝ), _
    filter_upwards [] with ε; exact univ_mem
  sets_of_superset h hs := by
    change ∀ᶠ ε in 𝓝[>] (0:ℝ), _
    filter_upwards [h] with ε he; exact mem_of_superset he hs
  inter_sets h g := by
    change ∀ᶠ ε in 𝓝[>] (0:ℝ), _
    filter_upwards [h,g] with ε he hg; exact inter_mem he hg

lemma narrow_delay (d i k) : (T.delay d).narrow i k = T.narrow i (d+k) := by
  ext s
  change (∀ᶠ ε in 𝓝[>] (0:ℝ), s ∈ (T.delay d).points k (T.collar i ε)) ↔ _
  simp only [T.delay_points]
  rfl

lemma narrow_later (i) {h k} (hk : h ≤ k) : T.narrow i k ≤ T.narrow i h := by
  intro s hs
  change ∀ᶠ ε in 𝓝[>] (0:ℝ), _
  filter_upwards [hs] with ε he
  exact T.later hk he

lemma narrow_child [m.NeBot] (i k) {δ} (hd : δ ∈ Ioc (0:ℝ) 1) : T.narrow i k ≤ T.points k (T.active (prev i) δ) :=
  fun _ h => (T.collar_child_active i k hd).mono fun _ he => he h

lemma narrow_zone [m.NeBot] (i k) : T.narrow i k ≤ T.points k (T.zone i) :=
  fun _ h => tiny.mono fun _ he => T.collar_zone i k he h

lemma narrow_large [m.NeBot] (i k) : Tendsto (T.re i) (T.narrow i k) atTop :=
  (T.re_large i k).mono_left (T.narrow_zone i k)

lemma narrow_estimate [m.NeBot] {k : ℕ} {c : ℝ} (hd : d < c)
    (he : ∀ᶠ ε in 𝓝[>] (0:ℝ), Expansion.Estimate (T.points k (T.collar i ε)) (T.re i) F c) :
    Expansion.Estimate (T.narrow i k) (T.re i) F d := by
  refine ⟨0,?_⟩
  change ∀ᶠ ε in 𝓝[>] (0:ℝ), _
  filter_upwards [he,tiny] with ε he hε
  change ∀ᶠ x in T.points k (T.collar i ε), ‖F x‖ ≤ Real.exp (0-d*T.re i x)
  simpa only [zero_sub,neg_mul] using he.absorb ((T.re_large i k).mono_left (T.collar_zone i k hε)) hd

def NearFits (ord : β × ℂ → Y) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => T.NearRow (top h) (T.eval ord D.root) ∧
    (∀ t, NearFits ord (D.next t) ((Nat.le_succ _).trans h)) ∧
    ∀ d, Expansion.Estimate (T.narrow (top h) 0) (T.re (top h)) (T.sideError ord D h d) d

variable {T} {D : Tree n Y q} {h : q ≤ n+1} {S : Support} {V : Point n Y → ℂ}
  {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}

lemma NearFits.delay (hD : T.NearFits ord D h) (d : ℕ) : (T.delay d).NearFits ord D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hD.1.delay d,fun t => ih (hD.2.1 t),fun r => ?_⟩
    rw [T.narrow_delay]
    obtain ⟨C,hC⟩ := hD.2.2 r
    exact ⟨C,hC.filter_mono (T.narrow_later _ (Nat.zero_le _))⟩

lemma NearFits.extract (hf : T.NearFits ord (.step V S H) hq) (ho : ∀ t ∉ S.set, H t = 0)
    {d t : ℝ} (ht : t ≤ d) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
      (T.eval ord V - T.partialSum ord (top hq) (insert t (S.cut d)) H) d := by
  rw [← T.off_cut ho (Finset.subset_insert _ _) (by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ht
    exact (Support.mem_cut.mp hu).2)]
  obtain ⟨C,hC⟩ := hf.2.2 d
  filter_upwards [hC] with ε he
  exact ⟨C,he⟩

variable [m.NeBot]
theorem Fits.near (hd : T.Fits ord D h) : T.NearFits ord D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hd.row.near,fun t => ih (hd.unroll.2.1 t),fun d => ?_⟩
    obtain ⟨c,hc,he⟩ := D.support.right_gap d
    refine T.narrow_estimate hc (tiny.mono fun ε hε => ?_)
    unfold sideError
    rw [← he]
    exact hd.unroll.2.2 c ε hε

lemma NearFits.incoming (hd : T.NearFits ord D ((Nat.le_succ q).trans hq))
    (hi : top hq ≠ 0) : T.Patchable (top hq) (T.eval ord D.root) := by
  cases q with
  | zero => exact (hi rfl).elim
  | succ q => exact NearRow.patchable hd.1 hi

end Hilbert16.Flags.Layout.Moving
