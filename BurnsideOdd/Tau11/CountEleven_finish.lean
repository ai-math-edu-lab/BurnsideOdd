import BurnsideOdd.Tau11.CountEleven_locality
import BurnsideOdd.Tau11.CountEleven_residues
import BurnsideOdd.Tau11.CountEleven_product
import BurnsideOdd.LemF12C3

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemF12
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T

theorem covered_end (hn : 413≤n) (HF : LemmaF T) {W Pre V Post u a : Wd m} {p M j : ℕ}
    (hW : W=Pre++GapMid.pw V 11++Post) (prim : Primitive V) (nr : V ∉ (C).Root)
    (scan : W ∈ S47.SCan C ((n:ℚ)/2+34))
    (hp : Pre.length<p) (hpv : p≤Pre.length+V.length)
    (endp : p+(M-1)*V.length+u.length<Pre.length+11*V.length)
    (oc : ∀ i, i<M → OccAt C 58 W (p+i*V.length) u) (h2 : u.length<2*V.length)
    (ha : a ∈ (C).Root) (hf : FracPower a u) (all : AllSh T W Pre.length 11 V.length p M)
    (hm : 5≤M) (lo : 3≤j) (hi : j<M) (zone : ZoneSide T W Pre.length (p+j*V.length)) :
    j=3 ∧ 92*a.length<u.length ∧ p-Pre.length<(V.length-u.length)+45*a.length := by
  obtain ⟨G,D,R,kind,seq,σ,wg,free,cut,H,cand,start,last⟩ := zone
  by_cases ext : pt seq 0≤Pre.length
  · have z : ZoneSide T W Pre.length (p+j*V.length) := ⟨G,D,R,kind,seq,σ,wg,free,cut,H,cand,start,last⟩
    obtain ⟨b,le,bound,four⟩ := zone_pack T (by omega) (by decide) (by omega) (by omega) hW prim nr
      (by convert scan using 2; ring) (by omega) hp hpv endp oc h2 ha hf (fun _ _ => z)
    have idx := bound j hi le_rfl
    exact ⟨by omega,(four (by omega)).2.2 HF all⟩
  · have w := Nat.mul_le_mul_right V.length lo
    exact False.elim (ext (four_head_outside T (by omega) hW prim ⟨hp,endp,oc⟩ hm all wg free cut H cand start (by omega)))

section Stage
variable (dec : Wd m → Wd m → Dec10 m)
variable {A B A'' E B'' V L R : Wd m}
local notation "W" => cZ T (RankR.tieCR T) dec A'' E B''
local notation "q" => off T (RankR.tieCR T) dec A'' E B'' + L.length
local notation "v" => V.length

set_option maxHeartbeats 1600000 in
theorem no_long11 (hk : 1≤k) (hT : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413≤n)
    (HF : LemmaF T) (hi : Inst T (RankR.tieCR T) dec A B A'' E B'') (hV : NonRoot T V)
    (h78 : R78 C V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B''=L++GapMid.pw V 11++R) :
    ¬ LongIn T W q (q+11*v) := by
  rintro ⟨P,u,S,b,hword,hmax,root,frac,high,hc,ec⟩
  have oc : OccAt C 58 W P.length u := ⟨P,S,⟨hword,hmax,b,root,frac,high⟩,rfl⟩
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have hv := hV.1.length_pos
  have hVR : V ∉ (C).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨Pre,Post,hW,hq⟩ := window_split T dec hw
  obtain ⟨p,M,hp,hpv,_,_,hM,hend,hex,hocc⟩ := family_exact T hW hv oc (hq ▸ hc) (hq ▸ ec)
  have F : Fam T W q (q+11*v) v p M u := ⟨hq ▸ hp,hq ▸ hend,hocc⟩
  have o0 : OccAt C 58 W p u := by simpa using hocc 0 hM
  have ep : p+u.length<Pre.length+11*v := by omega
  have hall := fun (d : ℕ) (w : Wd m) od (hd : q<d) (ed : d+w.length<q+11*v) =>
    all_congruent11 T dec hk hT odd hn hi hV h78 hw o0 (hq ▸ hp) (hq ▸ ep) od hd ed
  obtain ⟨a,ha,hf,_⟩ := o0.root
  have reserve := family_reserve T dec hk hT odd hn hi hV h78 hw hM (hq ▸ hp) (hq ▸ hpv) (hq ▸ hend) (hq ▸ hex) hocc ha hf hall
  have central := fun j (lo : 3≤j) (up : j+5<M) => central_zone T dec hk hT odd hn hi hV h78 hw hM F ha hf reserve lo up
  dsimp only at central
  rw [← hq] at hall central
  have hu := Cnt11.win_short T (by omega) (by decide) (by omega) hV h78 hW o0 hp ep
  have nine := strict_count hv hM hpv hu hex
  have eleven := strict_count_le hv hM hp hend
  have o1 : OccAt C 58 W (p+v) u := by simpa using hocc 1 (by omega)
  have over := span_overhang T hC hv o0 o1 ha hf
  obtain ⟨all,word⟩ := allSh_of_mod T hC hW hv hp hpv hex o0 hall
  have can : W ∈ (RankR.rankData T (RankR.tieCR T) dec).Can := ⟨_,rfl⟩
  have scan := N37.S.P719.Can_sub_lam_H T (RankR.tieCR T) dec
    (N37.hyp_tieCRB T (by omega) (by omega) odd hT) can
  have sc : W ∈ S47.SCan C ((n:ℚ)/2+34) := by convert scan using 2; ring
  have len : (W).length = Pre.length+11*v+Post.length := by rw [hW]; simp only [List.length_append, length_pw]
  let p' := (W).length-(p+(M-1)*v+u.length)
  have hP : (winv (C).inv Post).length = Post.length := winv_length _ _
  have hY : (winv (C).inv V).length = v := winv_length _ _
  have hU : (winv (C).inv u).length = u.length := winv_length _ _
  have hA : (winv (C).inv a).length = a.length := winv_length _ _
  have splitM (j : ℕ) (hj : j<M) : (M-1)*v = (M-1-j)*v + j*v := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have occInv : ∀ j, j<M → OccAt C 58 (winv (C).inv W) (p'+j*(winv (C).inv V).length) (winv (C).inv u) := by
    intro j hj
    have z := occAt_winv T hC (hocc (M-1-j) (by omega))
    rw [hY]
    have := splitM j hj
    have eq : p'+j*v = (W).length-(p+(M-1-j)*v)-u.length := by dsimp [p']; omega
    rwa [eq]
  have allInv : AllSh T (winv (C).inv W) (winv (C).inv Post).length 11 (winv (C).inv V).length p' M := by
    intro d w od hd ed
    rw [hP] at hd
    rw [hP,hY] at ed
    have om := mirror_occ T hC od
    have fits := od.end_le
    rw [winv_length] at fits
    have wl : (winv (C).inv w).length = w.length := winv_length _ _
    obtain ⟨j,hj,ej⟩ := all _ _ om (by omega) (by rw [wl]; omega)
    have eql := congrArg List.length (word _ _ om (by omega) (by rw [wl]; omega))
    rw [wl] at eql
    have := splitM j hj
    refine ⟨M-1-j,by omega,?_⟩
    rw [hY]
    dsimp [p']; omega
  have mirscan := GapMid.scan_winv_ctxR T (by omega) (by decide) (by omega) scan
  have sc' : winv (C).inv W ∈ S47.SCan C ((n:ℚ)/2+34) := by convert mirscan using 2; ring
  have hedge : p' ≤ Post.length+v := by
    have meq : M*v=(M-1)*v+v := by conv_lhs => rw [show M=M-1+1 by omega]; rw [Nat.add_mul,Nat.one_mul]
    dsimp [p']; omega
  have left (j) (lo : 3≤j) (up : j<M) (z : ZoneSide T W Pre.length (p+j*v)) :=
    covered_end T hn HF hW hV.1 hVR sc hp hpv hend hocc hu ha hf all (by omega) lo up z
  have right (j) (lo : 3≤M-1-j) (up : j<M) (z : ZoneSide T (winv (C).inv W)
      ((W).length-(Pre.length+11*v)) ((W).length-(p+j*v+u.length))) :
      M-1-j=3 ∧ 92*a.length<u.length ∧ p'-Post.length<(v-u.length)+45*a.length := by
    have s := splitM j up
    rw [show (W).length-(Pre.length+11*v)=(winv (C).inv Post).length by omega,
      show (W).length-(p+j*v+u.length)=p'+(M-1-j)*(winv (C).inv V).length by dsimp [p']; rw [hY]; omega] at z
    have ans := covered_end T hn HF (mirror_window T hW) (primitive_winv hC.inv_inv hV.1)
      (notRoot_winv T hC hVR) sc' (p := p') (by dsimp [p']; omega) (by rwa [hP,hY])
      (by rw [hP,hY,hU]; dsimp [p']; omega) occInv (by rwa [hU,hY]) (hC.root_inv a ha) (fracPower_winv _ hf)
      allInv (by omega) lo (by omega) z
    simpa only [hY,hU,hA,hP] using ans
  have p'e : p'+(p+(M-1)*v+u.length)=(W).length := by dsimp [p']; omega
  rcases (show M=9 ∨ M=10 ∨ M=11 by omega) with h | h | h
  · subst M
    rcases central 3 (by decide) (by decide) with z | z
    · obtain ⟨_,f1,f2⟩ := left 3 (by decide) (by decide) z
      omega
    · obtain ⟨_,f1,f2⟩ := right 5 (by decide) (by decide) z
      omega
  · subst M
    have LZ := central 3 (by decide) (by decide)
    have RZ := central 4 (by decide) (by decide)
    rcases LZ with z | z
    · obtain ⟨_,f1,f2⟩ := left 3 (by decide) (by decide) z
      rcases RZ with z | z
      · have h := (left 4 (by decide) (by decide) z).1; omega
      · obtain ⟨_,_,f3⟩ := right 6 (by decide) (by decide) z
        omega
    · have h := (right 5 (by decide) (by decide) z).1; omega
  · subst M
    rcases central 4 (by decide) (by decide) with z | z
    · have h := (left 4 (by decide) (by decide) z).1; omega
    · have h := (right 6 (by decide) (by decide) z).1; omega

end Stage

theorem shifts719_11 {m n : ℕ} (odd : n%2=1) (hn : 413≤n) : R557.Shifts719 m n 11 :=
  shifts719_of_noLong (by decide) fun k s A B A'' E B'' V L R hi hV h78 hw =>
    no_long11 s.val (s.val.dec (k+1)) (by omega) s.prop.1 odd hn
      (lemmaFAt_proved (by decide) hn k s) hi hV h78 hw

end BurnsideOdd.CountEleven
