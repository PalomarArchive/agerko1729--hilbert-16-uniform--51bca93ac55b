module

public import Hilbert16.Flags.SecantWeight

@[expose] public section

/-! Derive a transition for the differentiated row from
arbitrarily short displacements of the two inputs. The
loss for the parent and the second variation of the phase
is fixed before the step size. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Spectrum Expansion Implicit
variable {X : Type} {l : Filter X} {Z : X → ℂ}
    (hz : Tendsto (Complex.re ∘ Z) l atTop)
local notation "U" => Complex.re ∘ Z
local notation "G" => valueGrade hz

variable {n q : ℕ} {Y : Type} {S : Support} {J : Set Y} {D E : Tree n Y (q+1)}
    {x y : X → Point n Y} {H : ℝ → Point n Y → ℂ} {K : Point n Y → ℂ}

structure Perturb (x y : X → Point n Y) (D E : Tree n Y (q+1)) (K : Point n Y → ℂ)
    (H : ℝ → Point n Y → ℂ) (b a : ℝ) where
  phase : X → ℂ
  before : X → Point n Y
  after : X → Point n Y
  s : X → ℂ
  t : X → ℂ
  cancel : t*s = 1
  close : (G).holds a s
  back : (G).holds (-a) t
  loss : b ≤ 0
  pivot : (G).Secant (a+b) 0 s 0 (E.root ∘ x) (phase-Z)
  parent : (G).Secant a b s (D.root ∘ x) (K ∘ x) (D.root ∘ before)
  child : ∀ v ∈ D.support.set,(G).Secant a 0 s ((D.next v).root ∘ y) (H v ∘ y) ((D.next v).root ∘ after)
  crossed : Tree.Crossing before after phase l D

variable {hz} {a b : ℝ} (p : Perturb hz x y D E K H b a)

theorem Perturb.term (ha : 0 < a+b) {v : ℝ} (hv : v ∈ D.support.set) :
    (G).Secant (a+b) v p.s (Tree.crossingTerm y Z D v) (D.tangentAt E H x y Z v)
      (Tree.crossingTerm p.after p.phase D v) := by
  have hs := (G).weaken p.close (show a+b ≤ a by linarith [p.loss])
  let k := p.child v hv
  have hc : (G).Secant (a+b) 0 p.s ((D.next v).root ∘ y) (H v ∘ y) ((D.next v).root ∘ p.after) :=
    ⟨k.base,k.slope,(G).weaken k.error (by linarith [p.loss])⟩
  have he := (secant_weight hz hs ha p.pivot v).product hc ha.le hs
  have h : D.tangentAt E H x y Z v = weight Z (-v)*(H v ∘ y) +
      weight Z (-v)*((fun _ => -(v:ℂ))*(E.root ∘ x))*((D.next v).root ∘ y) := by
    ext; simp only [Tree.tangentAt,Tree.incomingTerm,Tree.eulerTerm,Pi.add_apply,Pi.mul_apply,comp_apply];ring
  rw [add_zero,← h] at he
  exact he

include p in
theorem Perturb.cut (ha : 0 < a+b) {e c : ℝ} (he : e ∈ lowerBounds D.support.set) (hb : e ≤ b)
    (hc : c ≤ a+(e+2*b)) (hD : Tree.Crossing x y Z l D) :
    (G).holds c (K ∘ x - ∑ v ∈ D.support.cut c,D.tangentAt E H x y Z v) := by
  let T := D.support.cut (a+c)
  have hu := Grade.Secant.sum T (fun t ht =>
    (p.term ha (Support.mem_cut.mp ht).1).weaker (he (Support.mem_cut.mp ht).1))
  have h₀ : e+2*b ≤ e := by linarith [p.loss]
  have hw : (G).Secant a (e+2*b) p.s (∑ t ∈ T,Tree.crossingTerm y Z D t)
      (∑ t ∈ T,D.tangentAt E H x y Z t) (∑ t ∈ T,Tree.crossingTerm p.after p.phase D t) :=
    ⟨(G).weaken hu.base h₀,(G).weaken hu.slope h₀,(G).weaken hu.error (by linarith)⟩
  have hv := (p.parent.weaker (h₀.trans hb)).minus hw
  have hs := (G).weaken p.close (show a+b ≤ a by linarith [p.loss])
  have ht := hv.precision p.back p.cancel (Rate.of_estimate (hD (a+c)) hz)
    (secant_scale hz hs ha p.pivot (p.crossed (a+c))) hc
  exact Response.QuotientEstimate.shorten hz (le_add_of_nonneg_left (show 0 ≤ a by linarith [p.loss])) ht (fun _ hv => (p.term ha hv).slope)

theorem perturbed_transition (hD : Tree.Crossing x y Z l D)
    (hp : ∀ᶠ a in atTop,Nonempty (Perturb hz x y D E K H b a)) :
    Support.Transitions l U (K ∘ x) D.support (D.tangentAt E H x y Z) := by
  intro r
  obtain ⟨c,hc,hgap⟩ := D.support.right_gap r
  obtain ⟨e,he⟩ := D.support.finite.bddBelow
  obtain ⟨a,⟨p⟩,ha,he'⟩ := (hp.and ((eventually_gt_atTop (-b)).and (eventually_ge_atTop (c-(min b e+2*b))))).exists
  have ht := p.cut (by linarith) (fun _ h => (min_le_right b e).trans (he h)) (min_le_left b e)
    (sub_le_iff_le_add.mp he') hD
  rw [hgap] at ht
  exact ⟨0,by simpa only [zero_sub,neg_mul] using ht r hc⟩

end Hilbert16.Flags
