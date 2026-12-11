import BurnsideOdd.LemH12XG

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12

section Window
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
variable {A B A'' E B'' V L R : Wd m}
local notation "C" => RankR.ctxR T
local notation "W" => cZ T (RankR.tieCR T) dec A'' E B''
local notation "q" => off T (RankR.tieCR T) dec A'' E B'' + L.length
local notation "v" => V.length

theorem ten_at_cut (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (odd : n % 2 = 1)
    (hn : 413 ≤ n) (hi : Inst T (RankR.tieCR T) dec A B A'' E B'')
    (hV : NonRoot T V) (h78 : R78 C V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L ++ GapMid.pw V 11 ++ R)
    {c d : ℕ} {u w : Wd m} (oc : OccAt C 58 W c u) (hc : q < c)
    (ec : c + u.length < q + 11*v) (od : OccAt C 58 W d w) (hd : q < d)
    (ed : d+w.length < q + 11*v) (hne : d % v ≠ c % v) :
    ∃ p, p % v = c % v ∧ q < p ∧ p ≤ q+v ∧ q+v ≤ p+u.length ∧ u.length < v ∧
      (p+9*v+u.length < q+11*v) ∧ (q+11*v ≤ p+10*v+u.length) ∧
      ∀ j, j < 10 → OccAt C 58 W (p+j*v) u := by
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have hv := hV.1.length_pos
  obtain ⟨Pre,Post,hW,hq⟩ := window_split T dec hw
  have hn' : 36*11+17 ≤ n := hn
  have hVR : V ∉ (C).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨p,M,hp,hpv,_,hmod,hM,hend,hex,hocc⟩ :=
    family_exact T hW hv oc (hq ▸ hc) (hq ▸ ec)
  have F : Fam T W q (q+11*v) v p M u := ⟨hq ▸ hp,hq ▸ hend,hocc⟩
  have hl := Sh719.longIn_of_fam T hM F
  obtain ⟨X,L₀,Mm,R₀,hI',hV',h78',hw',hX,hanc,hWX,hcZ,hl'⟩ :=
    Sh719.longWin_of T dec hT odd (by decide) hn' (d := 11*11+6) (by decide) (by omega)
      hi hV h78 hw hl
  have Z := Cnt15.zoneCountNTX4P T dec hk hT odd (by decide) hn' (d := 11*11+6) le_rfl
    (by omega) (Cnt3.zoneImgF2_holds T dec hk hT odd (by decide) hn' le_rfl (by omega))
    (New6.newShift6_of T (by decide) hn' (New6.earlyRes T (by decide) hn'))
    (Cnt15.allShiftNT4P_holds T) (Cnt15.nonshiftNT4_holds T dec hk hT odd (by decide) hn' le_rfl (by omega))
  obtain ⟨eA,eB,hZA,hZB,hcnt,hcnt2⟩ :=
    Z A B A'' E B'' hI' V hV' 11 L R hw' X L₀ Mm R₀ hX hanc hWX h78' hcZ hl' p M u hM F
  rw [← hq] at hZA hZB hd ed
  have ⟨_,bound⟩ := fam_bound T (by omega) (by decide) (by omega) (by omega) hW hV.1 hVR hM
    hp hend hex hocc hZA hZB hcnt hcnt2
  have short2 : ∀ b z, OccAt C 58 W b z → Pre.length < b → b+z.length < Pre.length+11*v →
      z.length < 2*v := fun b z ob h1 h2 =>
    Cnt11.win_short T (by omega) (by decide) (by omega) hV h78 hW ob h1 h2
  have ne : d % v ≠ p % v := by rwa [hmod]
  have upper := bound d w od hd ed (short2 d w od hd ed) ne
  have o0 : OccAt C 58 W p u := by simpa using hocc 0 hM
  have hu := short2 p u o0 hp (by have := Nat.zero_le ((M-1)*v); omega)
  have nine := strict_count hv hM hpv hu hex
  have hm3 : 3*v ≤ (M-1)*v := Nat.mul_le_mul_right _ (by omega)
  have o1 : OccAt C 58 W (p+v) u := by simpa using hocc 1 (by omega)
  have short : u.length < v := by
    by_contra! h
    exact ne (span_all T hC (by decide) hW hv hp (by omega) o0 o1 h short2 d w od hd ed)
  have lower := strict_count_short hv hM hpv short hex
  have MMid : M = 10 := by norm_num at upper; omega
  subst M
  rw [hq] at hp hpv hex hend
  exact ⟨p,hmod,hp,hpv,by omega,short,hend,hex,hocc⟩

theorem at_most_two_at_cut {W' : Wd m} {x : ℕ} (hn : 11 ≤ n) (s : Finset ℕ)
    (hs : ∀ b ∈ s, ∃ u, OccAt C 58 W' b u ∧ b ≤ x ∧ x ≤ b+u.length) : s.card ≤ 2 := by
  have hC := (RankR.hyps T (by omega) (by decide) hn).1
  refine Cnt8.meet2_core hC (by change 5*11+3 ≤ 58; decide) («W» := W') (l := x) (Q := x) ?_ s ?_
  · intro c w a i _ ha _ hi _ he _
    have hpos := (hC.root_primitive a ha).length_pos
    have hp : 0 < (3*(C).τ+1)*a.length := Nat.mul_pos (by omega) hpos
    omega
  · intro c hc
    obtain ⟨u,hu,le,re⟩ := hs c hc
    exact ⟨u,hu,re,le⟩

theorem two_residues (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (odd : n % 2 = 1)
    (hn : 413 ≤ n) (hi : Inst T (RankR.tieCR T) dec A B A'' E B'')
    (hV : NonRoot T V) (h78 : R78 C V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L ++ GapMid.pw V 11 ++ R)
    {c d b : ℕ} {u w z : Wd m} (oc : OccAt C 58 W c u) (hc : q < c)
    (ec : c + u.length < q + 11*v) (od : OccAt C 58 W d w) (hd : q < d)
    (ed : d+w.length < q + 11*v) (hne : d % v ≠ c % v) (ob : OccAt C 58 W b z)
    (hb : q < b) (eb : b+z.length < q+11*v) : b%v = c%v ∨ b%v = d%v := by
  by_contra! h
  obtain ⟨p,pc,_,pl,pr,_,_,_,op⟩ :=
    ten_at_cut T dec hk hT odd hn hi hV h78 hw oc hc ec od hd ed hne
  obtain ⟨r,rd,_,rl,rr,_,_,_,or'⟩ :=
    ten_at_cut T dec hk hT odd hn hi hV h78 hw od hd ed oc hc ec hne.symm
  obtain ⟨t,tb,_,tl,tr,_,_,_,ot⟩ :=
    ten_at_cut T dec hk hT odd hn hi hV h78 hw ob hb eb oc hc ec h.1.symm
  have ne₁ : p ≠ r := by rintro rfl; exact hne (rd.symm.trans pc)
  have ne₂ : p ≠ t := by rintro rfl; exact h.1 (tb.symm.trans pc)
  have ne₃ : r ≠ t := by rintro rfl; exact h.2 (tb.symm.trans rd)
  have bound := at_most_two_at_cut T (x := q+v) (W' := W) (by omega) {p,r,t} (by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨u,by simpa using op 0 (by decide),pl,pr⟩
    · exact ⟨w,by simpa using or' 0 (by decide),rl,rr⟩
    · exact ⟨z,by simpa using ot 0 (by decide),tl,tr⟩)
  simp [ne₁,ne₂,ne₃] at bound

end Window
end BurnsideOdd.CountEleven
