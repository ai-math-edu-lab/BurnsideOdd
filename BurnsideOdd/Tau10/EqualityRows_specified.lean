import BurnsideOdd.Tau10.EqualityRows_individual
import BurnsideOdd.Tau10.EqualityRows_original
import BurnsideOdd.Tau10.EqualityRows_untouched

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem factor_return85 {F P x b : Wd m} (f : FactorTurn s F P x b)
    (odd : n%2=1) (floor : 377≤n) (can : F∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (seed : 11*b.length≤x.length) (scan : f.W∈S47.SCan (ctxR s.val) ((n:ℚ)-85)) :
    canRw s.val (tieCR s.val) f.W=F := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pos := (ax.root_primitive _ f.turn.root).length_pos
  have nz : x++f.t≠[] := by intro nil;have := congrArg List.length nil;simp only [List.length_nil,List.length_append] at this;omega
  have turn : turnR (ctxR s.val) F f.W ((x++f.t).length/b.length : ℚ) :=
    S47i.TurnGR.of_data ⟨f.turn.hA,f.turn.can,f.turn.max,f.turn.root,f.negative,f.turn.hB⟩ nz rfl
  apply return85 odd floor can turn _ scan
  have bp : (0:ℚ)<b.length := by exact_mod_cast pos
  rw [le_div_iff₀ bp]
  exact_mod_cast (show 11*b.length≤(x++f.t).length by rw [List.length_append];omega)

theorem clip_conflict85 {X W Co T T' P u S A : Wd m} (floor : 377≤n)
    (xs : X∈S47.SCan (ctxR s.val) ((n:ℚ)-115)) (ws : W∈S47.SCan (ctxR s.val) ((n:ℚ)-85))
    (xsp : X=Co++T) (wsp : W=Co++T') (back : canRw s.val (tieCR s.val) W=A)
    (on : Turned s.val (tieCR s.val) X P u S) (keep : P++u <+: A)
    (clip : ClipRest s X W Co P) : False := by
  obtain ⟨U,F,d,⟨t,ht⟩,sep,hd,lt,c₁,c₂⟩ := clip
  let Z := U++F++GapMid.pw d 10
  have ex : X=Z++(t++T) := by rw [xsp,←ht];simp [Z,List.append_assoc]
  have ew : W=Z++(t++T') := by rw [wsp,←ht];simp [Z,List.append_assoc]
  have HX := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) xs
  have HW := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-85+74≤n;linarith) ws
  have before := c₁ _ _ ⟨P,S,on.1,rfl⟩ lt
  have dec := WindowGuard.two_separator_decision10 s.val floor (show Z=U++F++GapMid.pw d 10 from rfl) sep hd
    (ex ▸ HX) (ew ▸ HW) (ex ▸ on.1) lt (ex ▸ c₁) (ew ▸ c₂)
  rw [←ex,←ew] at dec
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have fl : U.length<Z.length := by have := (ax.root_primitive _ hd).length_pos;simp [Z,length_pw];omega
  obtain ⟨S',occ⟩ := L519.longOcc_common_prefix (R':=t++T') (show (ctxR s.val).LongOcc 53 (Z++(t++T)) P u S from ex ▸ on.1) (by omega)
  rw [←ew] at occ
  exact WindowGuard.kept_guard_of_common_prefix (tieCR s.val W) ax (S71c.rootNotInv_ctxR s.val (by omega) ax)
    HW (by change 10+10+1≤53;decide) occ (show P++u <+: canRw s.val (tieCR s.val) W by rwa [back]) (dec.mp on.2)

theorem specified_clip (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.P) (sides : r.b.sides=2) (per : r.b.periodic=1)
    (d : Bool) (clip : r.a.clipped d) (two : 2≤net r.trims d) : False := by
  obtain ⟨c,on⟩ := Ordinary.on_row r floor full kind sides per
  obtain ⟨pos,j,pa,lraw,rraw⟩ := placed_five r floor full kind sides per on
  have tight := r.hypotheses.1
  have orig := original_visible r floor full kind sides per
  obtain ⟨⟨fL⟩,⟨fR⟩⟩ := c.both_factor_turns odd floor tight pos
  obtain ⟨ls,rs⟩ := both_scans85 odd floor tight c pos ⟨j,pa,lraw,rraw⟩ fL fR
  obtain ⟨ca,cb,_⟩ := c.selected
  obtain ⟨_,_,lx,ly⟩ := c.seam_lengths floor tight pos
  cases d
  · obtain ⟨P,u,S,D,S',guard,_,_,len,keep,_⟩ := original_guard_L c odd floor tight pos orig pa.1 pa.2.1 fL
    obtain ⟨_,wc⟩ := left_common c odd floor tight pos fL
    have bd := (cut_arms r on pa).1
    change r.a.cuts.raw<w.q ∧ w.q<r.a.bd 1 at clip
    have entry := left_entry r on pa clip two
    rw [bd] at clip
    exact clip_conflict85 floor (scanX _) ls (commonL_X c) wc (factor_return85 fL odd floor ca lx ls)
      guard keep (left_clip odd floor tight c pos pa rraw clip entry.1 fL guard len entry.2)
  · have nf : ¬(ctxR s.val).IsFrac (seg r.a.cuts.X r.a.cuts.pp r.a.cuts.qq) :=
      fun ⟨b,hb,fb⟩ => raw_not_fraction r floor hb fb
    obtain ⟨P,u,S,S',guard,qq,_,_,guardI,keep,_⟩ := original_guard_R c odd floor tight pos orig pa.1 pa.2.1 nf fR
    obtain ⟨_,wc⟩ := right_common c odd floor tight pos fR
    have entry := right_entry r on pa lraw clip two
    have bd := (cut_arms r on pa).2
    change r.a.bd 5<stop w ∧ stop w<r.a.cuts.rawEnd at clip
    rw [bd] at clip
    have sx := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (scanX r.a.cuts)
    have seed : 11*c.reflectedRoot.length≤(inverseWord s c.y).length := by
      simpa [Ordinary.reflectedRoot,inverseWord,winv_length] using ly
    exact clip_conflict85 floor sx rs (commonR_X c) wc (factor_return85 fR odd floor
      (ordinary_inverse_can odd floor cb) seed rs) guardI keep
      (right_clip odd floor tight c pos pa lraw clip entry.1 fR guard qq entry.2)

theorem equality_two_clips (odd : n%2=1) (floor : 377≤n) : PLeaf10 m n (.P,0,2,2,2,1,3) := by
  classical
  intro k s w r key
  have full := full_of_group r (Or.inr (Or.inr (by simp [ledger,key])))
  simp only [Budget.tuple,Prod.mk.injEq] at key
  obtain ⟨kind,_,clips,_,side,per,marks⟩ := key
  have ct := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at ct
  have count := ct.2.1
  have tot := ct.2.2.2.2.2
  have both : r.a.clipped false ∧ r.a.clipped true := by
    change _=(if _ then 1 else 0)+(if _ then 1 else 0) at count
    split at count <;> split at count <;> first | exact ⟨by assumption,by assumption⟩ | omega
  by_cases l : 2≤net r.trims false
  · exact specified_clip r odd floor full kind side per false both.1 l
  · exact specified_clip r odd floor full kind side per true both.2 (by omega)

end BurnsideOdd.TenRows.EqualityRows
