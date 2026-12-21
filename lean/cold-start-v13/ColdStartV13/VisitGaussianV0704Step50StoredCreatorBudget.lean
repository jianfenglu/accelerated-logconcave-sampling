import ColdStartV13.VisitGaussianNativeComparisonStep
import ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2
import ColdStartV13.VisitGaussianV0704Step49CreatorRowBound

open private ColdStartV13.VisitGaussianOffTreeOutputIH.center_transport
  ColdStartV13.VisitGaussianOffTreeOutputIH.force_transport from ColdStartV13.VisitGaussianOffTreeOutputIH
namespace ColdStartV13.VisitGaussianV0704Step50StoredCreatorBudget
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareCenter
open ColdStartV13.VisitGaussianOffTreeCompareRoot ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2
open ColdStartV13.VisitRMS (rms)
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

structure Bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ}
    (s : Ω→State p d) (K : ℝ) : Prop where
  center : rms μ (fun w=>center (s w))≤K
  saved : ∀ a,rms μ (fun w=>stored (s w) a)≤K

theorem mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
    {s : Ω→State p d} {M N : ℝ} (B : Bounded μ s M) (H : M≤N) :
    Bounded μ s N :=
  ⟨B.center.trans H,fun j=>(B.saved j).trans H⟩

private theorem reference_stored {p : ℕ} {s q : State p d} {a : Addr p}
    (h : VisitGaussianOffTreeCompareVisit.reference s a=some q) :
    center q=stored s a ∧ ∀j,stored q j=stored s j := by
  unfold VisitGaussianOffTreeCompareVisit.reference referCfg at h
  cases hr : s.cfg.scope.getRow a with
  | none => simp only [hr,Option.map_none,reduceCtorEq] at h
  | some row =>
    have e := Option.some.inj (by simpa only [hr,Option.map_some] using h)
    rw [←e]
    exact ⟨by simp only [stored,hr,Option.elim_some];rfl,fun j=>rfl⟩

theorem reference {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
    {s s' : Ω→State p d} {M : ℝ} (B : Bounded μ s M)
    (a : Addr p) (h : ∀w,VisitGaussianOffTreeCompareVisit.reference (s w) a=some (s' w)) :
    Bounded μ s' M := by
  refine ⟨?_,?_⟩
  · rw [show (fun w=>center (s' w))=(fun w=>stored (s w) a) from
      funext (fun w=>(reference_stored (h w)).1)]
    exact B.saved a
  · intro j
    rw [show (fun w=>stored (s' w) j)=(fun w=>stored (s w) j) from
      funext (fun w=>(reference_stored (h w)).2 j)]
    exact B.saved j

/-- Root entries and every initial saved row have one shared creator
budget, before performing any reference lookup. -/
theorem root {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Data d) (X : E) (Z : Ω→E) (hZ : MemLp Z 2 μ) (i : Clock C.p)
    {M Q : ℝ} (hM : 0≤M) (hQ : 0≤Q) (hXZ : ‖X‖+rms μ Z≤M)
    (hForce : ∀ j,rms μ (fun w=>C.frame.force (ComparisonTableTree.rootRadius C.p j)
      (C.frame.rootSolve X (Z w) j))≤Q) :
    Bounded μ (fun w=>initial C .physical X (Z w) i) (M+(C.q^31)⁻¹*Q) := by
  have hRow (j : Clock C.p) := VisitGaussianV0704Step43RootMoments.affine μ C X Z hZ j hQ hForce
  have hx (j : Clock C.p) : rms μ (fun w=>center (initial C .physical X (Z w) j))≤M+(C.q^31)⁻¹*Q := by
    simp only [center_eq]
    exact (hRow j).trans (add_le_add hXZ
      (mul_le_mul_of_nonneg_right (VisitGaussianV0704Step49CreatorRowBound.root C) hQ))
  refine ⟨hx i,?_⟩
  rintro ⟨n,key⟩
  cases n with
  | zero =>
    cases key with
    | inl j => exact hx j
    | inr j =>
      change lpNorm (0 : Ω→E) 2 μ≤_
      rw [lpNorm_zero]
      exact add_nonneg hM (mul_nonneg (inv_nonneg.mpr (pow_nonneg C.frame.q_pos.le _)) hQ)
  | succ n =>
    change lpNorm (0 : Ω→E) 2 μ≤_
    rw [lpNorm_zero]
    exact add_nonneg hM (mul_nonneg (inv_nonneg.mpr (pow_nonneg C.frame.q_pos.le _)) hQ)

set_option maxHeartbeats 450000 in
/-- Every new original table pay: at a genuine parent with bound X,
uniformly bounded fitted forces Q cost exactly one q⁻³¹·Q term.
Independent noise is used only to obtain its own marginal RMS bill,
not to replace the realized center or fitted table. -/
theorem fresh_grid {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Data d) {b k : ℕ} {cfg : Config C.p d} {s : Ω→State C.p d}
    (F : Family C b (k+1) cfg s) (M : Moments μ s) (V : Ω→Step d)
    (HW : MemLp (fun w=>(V w).W) 2 μ) (HG : MemLp (fun w=>(V w).G) 2 μ)
    {X N Q : ℝ} (hQ : 0≤Q)
    (hX : rms μ (fun w=>center (s w))≤X)
    (hN : rms μ (fun w=>(V w).W)+rms μ (fun w=>(V w).G)≤N)
    (hF : ∀j,rms μ (fun w=>
      forceFit C (valid C (F.live w)) (center (s w)) ((V w).W,(V w).G) j)≤Q) :
    ∀ j,rms μ (fun w=>fit C (valid C (F.live w)) (center (s w)) ((V w).W,(V w).G) j)
      ≤X+N+(C.q^31)⁻¹*Q := by
  let hv := valid C F.ready
  have hr (w : Ω) : (s w).cfg.row.radius=cfg.row.radius :=
    congrArg (Label.r ∘ Layout.row) (F.layout w)
  have hd (w : Ω) : (s w).cfg.row.speed=cfg.row.speed :=
    congrArg (Label.δ ∘ Layout.row) (F.layout w)
  have hR (w : Ω) : radiusRatio C (s w)=VisitScales.R C.q (cfg.row.radius*cfg.row.speed) := by
    simp only [radiusRatio,hr w,hd w]
  have eqF (w : Ω) :
      forceFit C (valid C (F.live w)) (center (s w)) ((V w).W,(V w).G)=
        forceFit C hv (center (s w)) ((V w).W,(V w).G) :=
    ColdStartV13.VisitGaussianOffTreeOutputIH.force_transport C _ _ (hr w) (hR w) (hd w) _ _
  have eqX (w : Ω) :
      fit C (valid C (F.live w)) (center (s w)) ((V w).W,(V w).G)=
        fit C hv (center (s w)) ((V w).W,(V w).G) :=
    ColdStartV13.VisitGaussianOffTreeOutputIH.center_transport C _ _ (hr w) (hR w) (hd w) _ _
  simp only [eqF] at hF
  intro j
  simp only [eqX]
  have h := VisitGaussianPhysicalFitMoments.center_bound μ C hv
    (fun w=>center (s w)) (fun w=>(V w).W) (fun w=>(V w).G) M.center HW HG hQ hF j
  refine h.trans ?_
  have hA := add_le_add hX hN
  have hB := mul_le_mul_of_nonneg_right (VisitGaussianV0704Step49CreatorRowBound.auxiliary C hv) hQ
  change ((rms μ (fun w=>center (s w))+rms μ (fun w=>(V w).W))+rms μ (fun w=>(V w).G))+
    (bound C hv:ℝ)*Q≤_
  linarith only [hA,hB]


/-- The entire store evolves by the same affine numerical bill:
old entries are unchanged, each new entry is a genuine solved grid
row, and the output copy changes only its speed. -/
theorem output {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Data d) {b k : ℕ} {cfg : Config C.p d} {s : Ω→State C.p d}
    (F : Family C b (k+1) cfg s) (M : Moments μ s) (V : Ω→Step d)
    (HW : MemLp (fun w=>(V w).W) 2 μ) (HG : MemLp (fun w=>(V w).G) 2 μ)
    (hV : ∀w,(V w).W=normalizedW C (s w) (V w).S) (i : Clock C.p)
    {X N Q : ℝ} (hX : 0≤X) (hN₀ : 0≤N) (hQ : 0≤Q)
    (U : Bounded μ s X) (hN : rms μ (fun w=>(V w).W)+rms μ (fun w=>(V w).G)≤N)
    (hF : ∀j,rms μ (fun w=>
      forceFit C (valid C (F.live w)) (center (s w)) ((V w).W,(V w).G) j)≤Q) :
    Bounded μ (fun w=>advance C (s w) (valid C (F.live w)) (V w) i)
      (X+N+(C.q^31)⁻¹*Q) := by
  let T := fun w=>gridRows C.q C.L (s w).cfg (fun j=>(V w).S j) (fun j=>(V w).G j)
  let A := fun w=>forceFit C (valid C (F.live w)) (center (s w)) ((V w).W,(V w).G)
  let out := fun w=>VisitGaussianOffTreeCompareVisit.output (s w) (T w) (A w) i
  have eqOut : (fun w=>advance C (s w) (valid C (F.live w)) (V w) i)=out := by
    funext w
    simp only [out,advance,T,A,hV w]
    rfl
  have hl (w : Ω) : (s w).cfg.scope.length=cfg.scope.length := by
    simpa only [Function.comp_apply,layout,scopeLabels,List.length_map] using
      congrArg (List.length ∘ Layout.scope) (F.layout w)
  have hg w := (shapes C (F.live w).1).1
  have hB := fresh_grid μ C F M V HW HG hQ U.center hN hF
  have hextra : 0≤(C.q^31)⁻¹*Q := mul_nonneg (inv_nonneg.mpr (pow_nonneg C.frame.q_pos.le _)) hQ
  have hAll : 0≤X+N+(C.q^31)⁻¹*Q := by linarith
  have hM : X≤X+N+(C.q^31)⁻¹*Q := by linarith
  rw [eqOut]
  have hOut (w : Ω) :
      center (out w)=fit C (valid C (F.live w)) (center (s w)) ((V w).W,(V w).G) (outIndex i) := by
    have h := output_eq C (s w) (hg w) (valid C (F.live w)) (V w).S (V w).G i
    change center (VisitGaussianOffTreeCompareVisit.output (s w) (T w)
      (forceFit C (valid C (F.live w)) (center (s w)) (normalizedW C (s w) (V w).S,(V w).G)) i) =
      fit C (valid C (F.live w)) (center (s w)) (normalizedW C (s w) (V w).S,(V w).G) (outIndex i) at h
    have hn : normalizedW C (s w) (V w).S=(V w).W := (hV w).symm
    rw [hn] at h
    exact h
  have hGrid (w : Ω) (j : Cube C.p) :
      center (withRow (out w) (T w j))=fit C (valid C (F.live w)) (center (s w)) ((V w).W,(V w).G) j := by
    have h := grid_eq C (s w) (hg w) (valid C (F.live w)) (V w).S (V w).G i j
    change center (withRow (VisitGaussianOffTreeCompareVisit.output (s w) (T w)
      (forceFit C (valid C (F.live w)) (center (s w)) (normalizedW C (s w) (V w).S,(V w).G)) i) (T w j)) =
      fit C (valid C (F.live w)) (center (s w)) (normalizedW C (s w) (V w).S,(V w).G) j at h
    have hn : normalizedW C (s w) (V w).S=(V w).W := (hV w).symm
    rw [hn] at h
    exact h
  refine ⟨?_,?_⟩
  · rw [show (fun w=>center (out w))=(fun w=>fit C (valid C (F.live w)) (center (s w))
      ((V w).W,(V w).G) (outIndex i)) from funext hOut]
    exact hB (outIndex i)
  · rintro ⟨n,key⟩
    by_cases h₀:n<cfg.scope.length
    · have e : (fun w=>stored (out w) (n,key))=(fun w=>stored (s w) (n,key)) :=
        funext (fun w=>stored_old (s w) (T w) (A w) i (hg w) (n,key) ((hl w).symm ▸ h₀))
      rw [e]
      exact (U.saved _).trans hM
    · by_cases h₁:n=cfg.scope.length
      · cases key with
        | inl j =>
          have e : (fun w=>stored (out w) (n,Sum.inl j))=(0 : Ω→E) := by
            funext w
            unfold stored
            change (((s w).cfg.scope++[_] : Scope C.p d).getRow (n,Sum.inl j)).elim _ _=_
            rw [show n=(s w).cfg.scope.length by rwa [hl w],Scope.getRow_append_index]
            rfl
          rw [e]
          change lpNorm (0 : Ω→E) 2 μ≤_
          rw [lpNorm_zero]
          exact hAll
        | inr j =>
          have e : (fun w=>stored (out w) (n,Sum.inr j))=
              fun w=>fit C (valid C (F.live w)) (center (s w)) ((V w).W,(V w).G) j := by
            funext w
            unfold stored
            change (((s w).cfg.scope++[_] : Scope C.p d).getRow (n,Sum.inr j)).elim _ _=_
            rw [show n=(s w).cfg.scope.length by rwa [hl w],Scope.getRow_append_index]
            exact hGrid w j
          rw [e]
          exact hB j
      · have e : (fun w=>stored (out w) (n,key))=(0 : Ω→E) := by
          funext w
          unfold stored
          rw [Scope.getRow_of_outside]
          · rfl
          · change ((s w).cfg.scope++[_] : Scope C.p d).length≤n
            simp only [List.length_append,List.length_singleton,hl w]
            omega
        rw [e]
        change lpNorm (0 : Ω→E) 2 μ≤_
        rw [lpNorm_zero]
        exact hAll

end
end ColdStartV13.VisitGaussianV0704Step50StoredCreatorBudget
#print axioms ColdStartV13.VisitGaussianV0704Step50StoredCreatorBudget.root
#print axioms ColdStartV13.VisitGaussianV0704Step50StoredCreatorBudget.fresh_grid
#print axioms ColdStartV13.VisitGaussianV0704Step50StoredCreatorBudget.output
