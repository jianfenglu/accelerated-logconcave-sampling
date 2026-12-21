import ColdStartV13.V0903ActualLengthWindow
namespace ColdStartV13.V0903TimePhysicalIBP
open Set MeasureTheory
open VisitLengthDensity VisitLengthEnds V0903ActualLengthWindow
noncomputable section

/-- After closure of the authentic scalar KL derivative, only the
absolute price of the projected three-row error is needed. There is no
remaining separate integrability obligation for the signed pairing. -/
theorem actual (d t:ℕ)(D T C:ℝ→ℝ)(hd:ContinuousOn D (Icc lo hi))
    (rate:∀s∈Ioo lo hi,HasDerivAt D ((1/2:ℝ)*T s+C s) s)
    (iD:IntervalIntegrable (deriv D) volume lo hi)
    (iC:IntervalIntegrable (fun s=>density s*C s) volume lo hi):
    (1/2:ℝ)*(∫s,T s ∂law d t)=
      -(∫s in lo..hi,densitySlope s*D s)-(∫s,C s ∂law d t) := by
  have iR:IntervalIntegrable (fun s=>(1/2:ℝ)*T s+C s) volume lo hi:=
    iD.congr_uIoo (by
      intro s hs
      rw [uIoo_of_le lo_lt_hi.le] at hs
      exact (rate s hs).deriv)
  have cp:ContinuousOn density (uIcc lo hi):=by
    simpa only [uIcc_of_le lo_lt_hi.le] using continuousOn_density
  have mul:=iR.continuousOn_mul cp
  have iT:IntervalIntegrable (fun s=>density s*T s) volume lo hi:=by
    have eq:(fun s=>2*(density s*((1/2:ℝ)*T s+C s)-density s*C s))=
      (fun s=>density s*T s):=by funext s;ring
    exact eq ▸ (mul.sub iC).const_mul 2
  exact native_shear_average d t D T C (1/2) hd rate iR iT iC
end
end ColdStartV13.V0903TimePhysicalIBP
#assert_standard_axioms ColdStartV13.V0903TimePhysicalIBP.actual
