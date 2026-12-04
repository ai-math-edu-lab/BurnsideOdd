import BurnsideOdd.N37D
import BurnsideOdd.N37W
import BurnsideOdd.P725B

set_option maxHeartbeats 0

#n37weaken BurnsideOdd.N37.S.Flank.burnside_infinite_n38_11 18
  with BurnsideOdd.S72e.lemma_7_25P3 => BurnsideOdd.P725.lemma_7_25P5,
    BurnsideOdd.N37.hyp_tieCRBWider => BurnsideOdd.N37.hyp_tieCRB
  relax BurnsideOdd.N37.S.N37.seam_dataWB 20 8 18 8, BurnsideOdd.N37.S.N37.seamProd_holdsW_atB 20 8 18 8
