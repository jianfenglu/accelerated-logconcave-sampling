import ColdStartV13.VisitCoupledRMS

/-! The exact source creator edge gives a dimension-free RMS center
recursion. Shared primitive shift noise cancels before taking norms. -/
namespace ColdStartV13.VisitCreatorRMS

open MeasureTheory
open ColdStartV13.VisitRMS ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoupledDiscrepancy
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitScales ColdStartV13.VisitShift
open ColdStartV13.Quadrature ColdStartV13.QuadratureError

noncomputable section

variable {Ω : Type*} {p d : ℕ}

def shiftStandardization (q : ℝ) (noise : Noise p d) (n : ℕ) (cfg : Config p d)
    (C' Q : Addr p → Vec d) : Vec d :=
  let ρ := R q (cfg.row.radius*cfg.row.speed)
  (cfg.row.radius*endpoint ρ)⁻¹ • (shiftWith q noise n cfg C'-correction cfg.row Q)

theorem standardized_shift_eq (q : ℝ) (noise : Noise p d) (n : ℕ) (cfg : Config p d)
    (C' Q : Addr p → Vec d) (hr : cfg.row.radius≠0)
    (hw : endpoint (R q (cfg.row.radius*cfg.row.speed))≠0) :
    shiftWith q noise n cfg C' = correction cfg.row Q +
      (cfg.row.radius*endpoint (R q (cfg.row.radius*cfg.row.speed))) •
        shiftStandardization q noise n cfg C' Q := by
  unfold shiftStandardization
  rw [smul_inv_smul₀ (mul_ne_zero hr hw)]
  abel

private theorem correction_as_sum (r : Stored p d) (Q : Addr p→Vec d) :
    correction r Q = ∑ j : Fin r.refs.length, (r.refs.get j).2 • Q (r.refs.get j).1 := by
  unfold correction
  let f := fun aw : Addr p×ℝ => aw.2 • Q aw.1
  have he : List.ofFn (fun i : Fin r.refs.length => f (r.refs.get i)) = r.refs.map f := by
    change List.ofFn (f ∘ r.refs.get) = List.map f r.refs
    rw [← List.map_ofFn,List.ofFn_get]
  change (r.refs.map f).sum = _
  rw [← he,List.sum_ofFn]

private theorem correction_fixed (r : Stored p d) (Q : Addr p→Vec d)
    (xs : List (Addr p × ℝ)) (h : r.refs=xs) :
    correction r Q = ∑ j : Fin xs.length, (xs.get j).2 • Q (xs.get j).1 := by
  subst xs
  exact correction_as_sum r Q

structure Creator {Ω : Type*} (p d : ℕ) (q L : ℝ) (n : ℕ) where
  cfg : Ω→Config p d
  noise : Ω→Noise p d
  grad : Vec d→Vec d
  good : ∀ z, Good (cfg z)
  radius : ℝ
  speed : ℝ
  radius_eq : ∀ z, (cfg z).row.radius=radius
  speed_eq : ∀ z, (cfg z).row.speed=speed
  refs : List (Addr p×ℝ)
  refs_eq : ∀ z, (cfg z).row.refs=refs
  x : Ω→Vec d
  Q : Ω→Addr p→Vec d
  Qnext : Ω→Cube p→Vec d
  idealRef : Ω→Addr p→Vec d

variable {q L : ℝ} {n : ℕ}

def parentDelta (D : Creator (Ω:=Ω) p d q L n) (z : Ω) : Space d :=
  WithLp.toLp 2 (formalCenter (D.cfg z).row (D.Q z)-D.x z)

def referenceError (D : Creator (Ω:=Ω) p d q L n)
    (j : Fin D.refs.length) (z : Ω) : Space d :=
  WithLp.toLp 2 (refValue q L D.grad (D.noise z) n (D.cfg z) (D.refs.get j).1-
    D.idealRef z (D.refs.get j).1)

def creatorFraction (D : Creator (Ω:=Ω) p d q L n) (i : Cube p) : ℝ :=
  tAt p (R q (D.radius*D.speed)) i / endpoint (R q (D.radius*D.speed))

def childDelta (D : Creator (Ω:=Ω) p d q L n) (i : Cube p) (z : Ω) : Space d :=
  let cfg := D.cfg z
  let W := shiftStandardization q (D.noise z) n cfg (D.idealRef z) (D.Q z)
  let G := readGain (D.noise z) cfg
  let y := actualGrid q L D.grad (D.noise z) n cfg i
  WithLp.toLp 2 (formalCenter y (extendedForce cfg.scope.length (D.Q z) (D.Qnext z)) -
    localComparisonCenter q L cfg (D.x z) W G (D.Qnext z) i)

theorem child_delta_eq (D : Creator (Ω:=Ω) p d q L n) (i : Cube p) (z : Ω)
    (hr : D.radius ≠ 0) (hw : endpoint (R q (D.radius*D.speed))≠0) :
    childDelta D i z = parentDelta D z +
      (creatorFraction D i) • (∑ j, (D.refs.get j).2 • referenceError D j z) := by
  let cfg := D.cfg z
  let S := shiftWith q (D.noise z) n cfg (refValue q L D.grad (D.noise z) n cfg)
  let S' := shiftWith q (D.noise z) n cfg (D.idealRef z)
  let W := shiftStandardization q (D.noise z) n cfg (D.idealRef z) (D.Q z)
  let G := readGain (D.noise z) cfg
  have hr' : cfg.row.radius≠0 := (D.radius_eq z).symm ▸ hr
  have hw' : endpoint (R q (cfg.row.radius*cfg.row.speed))≠0 := by
    change endpoint (R q ((D.cfg z).row.radius*(D.cfg z).row.speed))≠0
    rwa [D.radius_eq,D.speed_eq]
  have hS := standardized_shift_eq q (D.noise z) n cfg (D.idealRef z) (D.Q z) hr' hw'
  have hΔ := grid_delta_exact q L cfg (D.good z) S S' (D.x z) W G (D.Q z) (D.Qnext z) i hw' hS
  have hFr : tAt p (R q (cfg.row.radius*cfg.row.speed)) i /
      endpoint (R q (cfg.row.radius*cfg.row.speed)) = creatorFraction D i := by
    unfold cfg creatorFraction
    rw [D.radius_eq,D.speed_eq]
  dsimp only at hΔ
  rw [hFr] at hΔ
  have hShift : S-S' =
      ∑ j : Fin D.refs.length, (D.refs.get j).2 •
        (refValue q L D.grad (D.noise z) n cfg (D.refs.get j).1-D.idealRef z (D.refs.get j).1) := by
    unfold S S'
    rw [coupled_shift_sub]
    exact correction_fixed _ _ D.refs (D.refs_eq z)
  change WithLp.toLp 2 (formalCenter (gridRows q L cfg S G i)
      (extendedForce cfg.scope.length (D.Q z) (D.Qnext z))-
      localComparisonCenter q L cfg (D.x z) W G (D.Qnext z) i) = _
  rw [hΔ,hShift]
  simp only [parentDelta,referenceError,WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_sum,cfg]

theorem creator_fraction_le_one (D : Creator (Ω:=Ω) p d q L n) (i : Cube p)
    (hw : endpoint (R q (D.radius*D.speed))≠0) : |creatorFraction D i|≤1 := by
  have hpos : 0<endpoint (R q (D.radius*D.speed)) := lt_of_le_of_ne (Real.sqrt_nonneg _) hw.symm
  obtain ⟨hv₀,hv₁⟩ := node_mem_unitInterval (2^p) i.2.1
  obtain ⟨ht₀,ht₁⟩ := time_bounds p (R q (D.radius*D.speed)) hv₀ hv₁
  unfold creatorFraction tAt
  rw [abs_of_nonneg (div_nonneg ht₀ hpos.le),div_le_iff₀ hpos,one_mul]
  exact ht₁

def terminalCentered (D : Creator (Ω:=Ω) p d q L n) (z : Ω) : Space d :=
  WithLp.toLp 2 ((D.cfg z).row.center-D.x z)

def storedForce (D : Creator (Ω:=Ω) p d q L n) (j : Fin D.refs.length) (z : Ω) : Space d :=
  WithLp.toLp 2 (D.Q z (D.refs.get j).1)

theorem terminal_centered_eq (D : Creator (Ω:=Ω) p d q L n) (z : Ω) :
    terminalCentered D z = parentDelta D z - ∑ j, (D.refs.get j).2 • storedForce D j z := by
  unfold terminalCentered
  rw [terminal_center_exact (D.cfg z) (D.Q z) (D.x z),
    correction_fixed (D.cfg z).row (D.Q z) D.refs (D.refs_eq z)]
  simp only [parentDelta,storedForce,WithLp.toLp_sub,WithLp.toLp_sum,WithLp.toLp_smul]

variable [MeasurableSpace Ω]

theorem creator_delta_rms (μ : Measure Ω) (D : Creator (Ω:=Ω) p d q L n) (i : Cube p)
    (hr : D.radius≠0) (hw : endpoint (R q (D.radius*D.speed))≠0)
    (hParent : MemLp (parentDelta D) 2 μ)
    (hRefs : ∀ j, MemLp (referenceError D j) 2 μ) :
    MemLp (childDelta D i) 2 μ ∧
    rms μ (childDelta D i) ≤ rms μ (parentDelta D)+
      ∑ j, |(D.refs.get j).2| * rms μ (referenceError D j) := by
  have he : childDelta D i = parentDelta D+
      creatorFraction D i • (fun z => ∑ j, (D.refs.get j).2 • referenceError D j z) :=
    funext (fun z => child_delta_eq D i z hr hw)
  obtain ⟨hm,hh⟩ := rms_weighted_sum_le μ (fun j => (D.refs.get j).2) (referenceError D) hRefs
  have hm' := hm.const_smul (creatorFraction D i)
  rw [he]
  refine ⟨hParent.add hm', (rms_add_le μ hParent hm').trans ?_⟩
  rw [rms_smul]
  refine add_le_add le_rfl ((mul_le_of_le_one_left (rms_nonneg μ _) (creator_fraction_le_one D i hw)).trans hh)


theorem terminal_center_rms (μ : Measure Ω) (D : Creator (Ω:=Ω) p d q L n)
    (hParent : MemLp (parentDelta D) 2 μ)
    (hQ : ∀ j, MemLp (storedForce D j) 2 μ)
    {CB M : ℝ} (hM : 0≤M) (hCoeff : ∑ j, |(D.refs.get j).2| ≤ CB)
    (hQbound : ∀ j, rms μ (storedForce D j) ≤ M) :
    MemLp (terminalCentered D) 2 μ ∧
    rms μ (terminalCentered D) ≤ rms μ (parentDelta D)+CB*M := by
  have he : terminalCentered D = parentDelta D -
      (fun z => ∑ j, (D.refs.get j).2 • storedForce D j z) := funext (terminal_centered_eq D)
  obtain ⟨hm,hb⟩ := rms_weighted_sum_le μ (fun j => (D.refs.get j).2) (storedForce D) hQ
  rw [he]
  refine ⟨hParent.sub hm,(rms_sub_le μ hParent hm).trans (add_le_add le_rfl (hb.trans ?_))⟩
  calc
    _ ≤ ∑ j, |(D.refs.get j).2| * M := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hQbound i) (abs_nonneg _))
    _ = (∑ j, |(D.refs.get j).2|)*M := (Finset.sum_mul ..).symm
    _ ≤ CB*M := mul_le_mul_of_nonneg_right hCoeff hM

end
end ColdStartV13.VisitCreatorRMS
