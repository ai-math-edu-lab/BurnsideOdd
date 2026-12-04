import BurnsideOdd.Sp12AOSide
import BurnsideOdd.Sp12AHSplit
import BurnsideOdd.Sp12AGOneArm
import BurnsideOdd.Sp12AZFinal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AO

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X Sp12U

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem shared_spell (hn : 449≤n) {Z A L Y w G a P u S : Wd m} {p : ℕ}
    (D : PatD (ctxR T) Y w G a) (sp : seg Z p (p+w.length)=w)
    (lz : L <+: Z) (la : L <+: A) (room : p+w.length ≤ L.length)
    (H : (ctxR T).WordHyp 63 Z) (H' : (ctxR T).WordHyp 63 A)
    (hl : (ctxR T).LongOcc 63 Z P u S) (bf : P.length+u.length ≤ p)
    (spell : SpellRef (ctxR T) u S (p-(P.length+u.length))) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR T) 63 Z).sys (ctxR T))
      ((TState.ofWord (ctxR T) 63 A).sys (ctxR T)) W J J' P.length := by
  obtain ⟨pz,pa⟩ := shared_span lz la room sp
  have ts : (Z.take p).length=p := by
    have := room.trans lz.length_le
    rw [List.length_take]; omega
  obtain ⟨l,s,hw⟩ := D.pow
  let Pre := Z.take p
  let Xc := Pre++l++GapMid.pw a 12
  have xpre : Xc <+: Pre++w := ⟨s, by rw [← hw]; simp only [Xc, GapMid.pw, List.append_assoc, ctxR_τ]⟩
  obtain ⟨R,ez⟩ := xpre.trans pz
  obtain ⟨R',ea⟩ := xpre.trans pa
  have hl' : (ctxR T).LongOcc 63 (Xc++R) P u S := by rw [ez]; exact hl
  have hu : P.length+u.length ≤ Pre.length := by rw [ts]; exact bf
  have hS : S = (Pre.drop (P.length+u.length) ++ l) ++ GapMid.pw a 12 ++ R := by
    have e2 := congrArg (List.drop (P.length+u.length)) hl'.1
    rw [List.drop_left' (by simp : (P ++ u).length = P.length+u.length)] at e2
    rw [← e2]; simp only [Xc, List.append_assoc]; rw [List.drop_append_of_le_length hu]
  have spell' : SpellRef (ctxR T) u ((Pre.drop (P.length+u.length) ++ l) ++ GapMid.pw a 12 ++ R)
      (Pre.length-(P.length+u.length)) := by rw [← hS, ts]; exact spell
  obtain ⟨W,J,J',h⟩ := shared_one T hn (X:=Xc) (U:=Pre) (F:=l) (R:=R) (R':=R') rfl D.root
    (by rw [ez]; exact H) (by rw [ea]; exact H') hl' hu spell'
  rw [ez,ea] at h
  exact ⟨W,J,J',h⟩

namespace Window

open Sp12C Sp12D Sp12E Sp12P Sp12P.Window

variable {r : ℕ} (d : Sp12P.Window m n r)

theorem left_one (odd : n%2=1) (hn : 449≤n) (hl : 0<d.nl) {P u S : Wd m}
    (tr : Turned d.T (tieCR d.T) d.X P u S) (bf : P.length+u.length ≤ d.pp)
    (spell : ∀ p₀ : ℕ, d.pp ≤ p₀ → p₀+d.w.length ≤ min d.qq d.l₀.length →
      seg d.X p₀ (p₀+d.w.length) = d.w → SpellRef (ctxR d.T) u S (p₀-(P.length+u.length))) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR d.T) 63 d.X).sys (ctxR d.T))
      ((TState.ofWord (ctxR d.T) 63 d.A).sys (ctxR d.T)) W J J' P.length := by
  obtain ⟨p,lo,hi,sp⟩ := d.left_span hn (K:=0) hl
  have e0 : Pat d.Y d.w 0 = d.w := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_zero, List.flatten_nil, List.nil_append]
  rw [e0] at hi sp
  have anc := d.fw.2.2.2.2.2.1
  have inst := d.fw.1.1
  have lz : d.l₀ <+: d.X := ⟨_,by rw [anc.1,List.append_assoc]⟩
  have la : d.l₀ <+: d.A := anc.2.1.trans inst.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-137+88≤n;linarith) d.fw.2.2.2.2.1
  obtain ⟨H',-⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data d.T d.dec d.stage.property.1 odd (by decide) hn inst.1
  exact shared_spell d.T hn (d.patData hn) sp lz la (by omega) H H' tr.1 (by omega) (spell p lo hi sp)

end Window

end BurnsideOdd.Sp12AO
