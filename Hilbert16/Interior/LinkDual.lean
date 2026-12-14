module

public import Hilbert16.Interior.LinkGrid
public import Hilbert16.Transfer.Clusters.Scalar
public import Hilbert16.Transfer.Clusters.Lattice

@[expose] public section

/-! # Two affine rates and the corresponding cluster alphabet -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links.Dual
open Transfer.Cluster

structure Profile (I : Type) where
  live : Set I
  damp : Charge
  left : I → Bool
  ω : I → Charge

def rate (a : Charge) (d : ℝ) := a.1+a.2*d
def shift (d : ℝ) (a : Charge) : Charge := (rate a d,a.2)

theorem value_shift (a : Charge) (d s : ℝ) : value (shift d a) (↑(s-d)) = (rate a s : ℂ) := by
  unfold value shift rate
  push_cast
  ring

theorem height_shift (a : Charge) (d s : ℝ) : height (↑(s-d)) (shift d a) = rate a s := by
  change (value (shift d a) (↑(s-d))).re = _
  rw [value_shift,Complex.ofReal_re]

variable {I : Type} (P : Profile I)

def active := some '' P.live
def degree : Option I → ℕ | none => 1 | some _ => 0

def letters (d : ℝ) : Letters (Option I) where
  damp := shift d P.damp
  left | none => 0 | some i => if P.left i then shift d (P.ω i) else 0
  right | none => 0 | some i => if P.left i then 0 else shift d (P.ω i)
  degree := degree

structure Margin (s A : ℝ) : Prop where
  damp : 0 ≤ rate P.damp s
  sign : ∀ i, 0 ≤ rate (P.ω i) s
  speed : ∀ i ∈ P.live, 2*A ≤ rate (P.ω i) s

theorem fast {s A : ℝ} (h : Margin P s A) (d : ℝ) :
    (letters P d).Fast (active P) (height (↑(s-d))) A := by
  constructor
  · simpa only [letters,height_shift] using h.damp
  · rintro (_|i)
    · simp [letters]
    cases he : P.left i <;> simp only [letters,he,Bool.false_eq_true,↓reduceIte,height_shift,map_zero,le_refl,h.sign]
  · rintro (_|i)
    · simp [letters]
    cases he : P.left i <;> simp only [letters,he,Bool.false_eq_true,↓reduceIte,height_shift,map_zero,le_refl,h.sign]
  rintro _ ⟨i,hi,rfl⟩
  cases he : P.left i <;> simpa only [letters,he,Bool.false_eq_true,↓reduceIte,height_shift,map_zero,
    zero_add,add_zero] using h.speed i hi

structure Principal (d A : ℝ) : Prop where
  damp : P.damp ≠ 0 → 0 < rate P.damp d
  speed : ∀ i, 0 < rate (P.ω i) d
  fast : ∀ i ∈ P.live, 4*A ≤ rate (P.ω i) d

variable {P} {A d : ℝ}

theorem Principal.margin (h : Principal P d A) : Margin P d (2*A) :=
  ⟨by by_cases hz : P.damp = 0; simp [hz,rate]; exact (h.damp hz).le,
    fun i => (h.speed i).le,fun i hi => by linarith [h.fast i hi]⟩

theorem Principal.rates [Finite I] (h : Principal P d A) (hA : 0 < A) :
    ∃ R : Rates A, (letters P d).Generators R.S := by
  apply Letters.rates _ hA
  · exact fun he => h.damp (fun hz => he (by simp [letters,shift,rate,hz]))
  · rintro (_|i)
    · simp [letters]
    cases he : P.left i <;> simp [letters,he,shift,h.speed i]
  rintro (_|i)
  · simp [letters]
  cases he : P.left i <;> simp [letters,he,shift,h.speed i]

theorem Principal.near [Finite I] (h : Principal P d A) (hA : 0 < A) :
    ∀ᶠ s in 𝓝 d, Margin P s A := by
  have hc (a : Charge) : Continuous (rate a) := continuous_const.add (continuous_const.mul continuous_id)
  have hd : ∀ᶠ s in 𝓝 d, 0 ≤ rate P.damp s := by
    by_cases hz : P.damp = 0
    · exact .of_forall fun _ => by simp [hz,rate]
    exact ((hc _).continuousAt.tendsto.eventually_const_lt (h.damp hz)).mono fun _ ht => ht.le
  have hs := eventually_all.mpr fun i => (hc _).continuousAt.tendsto.eventually_const_lt (h.speed i)
  have hf : ∀ᶠ s in 𝓝 d, ∀ i ∈ P.live, 2*A < rate (P.ω i) s := by
    refine (Set.toFinite _).eventually_all.mpr fun i hi => (hc _).continuousAt.tendsto.eventually_const_lt ?_
    linarith [h.fast i hi]
  filter_upwards [hd,hs,hf] with s hd hs hf
  exact ⟨hd,fun i => (hs i).le,fun i hi => (hf i hi).le⟩

end Hilbert16.Interior.Links.Dual

