import LJ.Smaller.Chain
import LJ.Price9.Panels00
import LJ.Price9.Panels01
import LJ.Price9.Panels02
import LJ.Price9.Panels03
import LJ.Price9.Panels04
import LJ.Price9.Panels05
import LJ.Price9.Panels06
import LJ.Price9.Panels07
import LJ.Price9.Panels08
import LJ.Price9.Panels09
import LJ.Price9.Panels10
import LJ.Price9.Panels11
import LJ.Price9.Panels12
import LJ.Price9.Panels13
import LJ.Price9.Panels14
import LJ.Price9.Panels15
import LJ.Price9.Panels16
import LJ.Price9.Panels17
import LJ.Price9.Panels18
import LJ.Price9.Panels19
import LJ.Price9.Panels20
import LJ.Price9.Panels21
import LJ.Price9.Panels22
import LJ.Price9.Panels23
import LJ.Price9.Panels24
import LJ.Price9.Panels25
import LJ.Price9.Panels26
import LJ.Price9.Panels27

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace LJ.Price9
open LJ.Mix LJ.Tri

theorem tail332 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 18705625 12926067 none := block332 h
theorem tail331 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3223868827025 2236752485814 none :=
  (block331 h).join (tail332 h) (by decide +kernel)
theorem tail330 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1618429380625 1124341779336 none :=
  (block330 h).join (tail331 h) (by decide +kernel)
theorem tail329 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 60769974041250 42259779036984 none :=
  (block329 h).join (tail330 h) (by decide +kernel)
theorem tail328 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 234956927750000 168142227831732 none :=
  (block328 h).join (tail329 h) (by decide +kernel)
theorem tail327 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1556513901250 1118376242907 none :=
  (block327 h).join (tail328 h) (by decide +kernel)
theorem tail326 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 390696390625 281085444834 none :=
  (block326 h).join (tail327 h) (by decide +kernel)
theorem tail325 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 14670154781250 10564944759246 none :=
  (block325 h).join (tail326 h) (by decide +kernel)
theorem tail324 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 56684375069375 42035556957933 none :=
  (block324 h).join (tail325 h) (by decide +kernel)
theorem tail323 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3004125688025 2236752485814 none :=
  (block323 h).join (tail324 h) (by decide +kernel)
theorem tail322 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1508115105625 1124341779336 none :=
  (block322 h).join (tail323 h) (by decide +kernel)
theorem tail321 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 56627812691250 42259779036984 none :=
  (block321 h).join (tail322 h) (by decide +kernel)
theorem tail320 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 218664412760000 168142227831732 none :=
  (block320 h).join (tail321 h) (by decide +kernel)
theorem tail319 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1448581241800 1118376242907 none :=
  (block319 h).join (tail320 h) (by decide +kernel)
theorem tail318 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 181802251250 140542722417 none :=
  (block318 h).join (tail319 h) (by decide +kernel)
theorem tail317 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 6826444342500 5282472379623 none :=
  (block317 h).join (tail318 h) (by decide +kernel)
theorem tail316 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 7526345185625 6005079565419 none :=
  (block316 h).join (tail317 h) (by decide +kernel)
theorem tail315 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 398876884175 319536069402 none :=
  (block315 h).join (tail316 h) (by decide +kernel)
theorem tail314 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1401694275625 1124341779336 none :=
  (block314 h).join (tail315 h) (by decide +kernel)
theorem tail313 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 52631845271250 42259779036984 none :=
  (block313 h).join (tail314 h) (by decide +kernel)
theorem tail312 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 202957257590000 168142227831732 none :=
  (block312 h).join (tail313 h) (by decide +kernel)
theorem tail311 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1344526402450 1118376242907 none :=
  (block311 h).join (tail312 h) (by decide +kernel)
theorem tail310 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 337485975625 281085444834 none :=
  (block310 h).join (tail311 h) (by decide +kernel)
theorem tail309 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 12672171071250 10564944759246 none :=
  (block309 h).join (tail310 h) (by decide +kernel)
theorem tail308 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 48830797484375 42035556957933 none :=
  (block308 h).join (tail309 h) (by decide +kernel)
theorem tail307 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 83480849375 72153305994 none :=
  (block307 h).join (tail308 h) (by decide +kernel)
theorem tail306 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 41908609375 36269089656 none :=
  (block306 h).join (tail307 h) (by decide +kernel)
theorem tail305 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 48782071781250 42259779036984 none :=
  (block305 h).join (tail306 h) (by decide +kernel)
theorem tail304 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 187835462240000 168142227831732 none :=
  (block304 h).join (tail305 h) (by decide +kernel)
theorem tail303 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1244349383200 1118376242907 none :=
  (block303 h).join (tail304 h) (by decide +kernel)
theorem tail302 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 156170405000 140542722417 none :=
  (block302 h).join (tail303 h) (by decide +kernel)
theorem tail301 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 5864000970000 5282472379623 none :=
  (block301 h).join (tail302 h) (by decide +kernel)
theorem tail300 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 45123518624375 42035556957933 none :=
  (block300 h).join (tail301 h) (by decide +kernel)
theorem tail299 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2391430112225 2236752485814 none :=
  (block299 h).join (tail300 h) (by decide +kernel)
theorem tail298 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1200532950625 1124341779336 none :=
  (block298 h).join (tail299 h) (by decide +kernel)
theorem tail297 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 45078492221250 42259779036984 none :=
  (block297 h).join (tail298 h) (by decide +kernel)
theorem tail296 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 173299026710000 168142227831732 none :=
  (block296 h).join (tail297 h) (by decide +kernel)
theorem tail295 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1148050184050 1118376242907 none :=
  (block295 h).join (tail296 h) (by decide +kernel)
theorem tail294 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 288169005625 281085444834 none :=
  (block294 h).join (tail295 h) (by decide +kernel)
theorem tail293 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 10820381291250 10564944759246 none :=
  (block293 h).join (tail294 h) (by decide +kernel)
theorem tail292 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 343492394375 347401297173 none :=
  (block292 h).join (tail293 h) (by decide +kernel)
theorem tail291 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 18204211025 18485557734 none :=
  (block291 h).join (tail292 h) (by decide +kernel)
theorem tail290 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1105792455625 1124341779336 none :=
  (block290 h).join (tail291 h) (by decide +kernel)
theorem tail289 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 41521106591250 42259779036984 none :=
  (block289 h).join (tail290 h) (by decide +kernel)
theorem tail288 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 22763993000000 24020318261676 none :=
  (block288 h).join (tail289 h) (by decide +kernel)
theorem tail287 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 150804115000 159768034701 none :=
  (block287 h).join (tail288 h) (by decide +kernel)
theorem tail286 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 132485281250 140542722417 none :=
  (block286 h).join (tail287 h) (by decide +kernel)
theorem tail285 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4974654562500 5282472379623 none :=
  (block285 h).join (tail286 h) (by decide +kernel)
theorem tail284 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 38147980769375 42035556957933 none :=
  (block284 h).join (tail285 h) (by decide +kernel)
theorem tail283 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2021744596025 2236752485814 none :=
  (block283 h).join (tail284 h) (by decide +kernel)
theorem tail282 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1014945405625 1124341779336 none :=
  (block282 h).join (tail283 h) (by decide +kernel)
theorem tail281 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 38109914891250 42259779036984 none :=
  (block281 h).join (tail282 h) (by decide +kernel)
theorem tail280 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 145982235110000 168142227831732 none :=
  (block280 h).join (tail281 h) (by decide +kernel)
theorem tail279 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 967085246050 1118376242907 none :=
  (block279 h).join (tail280 h) (by decide +kernel)
theorem tail278 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 242745480625 281085444834 none :=
  (block278 h).join (tail279 h) (by decide +kernel)
theorem tail277 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 9114785441250 10564944759246 none :=
  (block277 h).join (tail278 h) (by decide +kernel)
theorem tail276 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 34879721774375 42035556957933 none :=
  (block276 h).join (tail277 h) (by decide +kernel)
theorem tail275 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1848535298225 2236752485814 none :=
  (block275 h).join (tail276 h) (by decide +kernel)
theorem tail274 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 927991800625 1124341779336 none :=
  (block274 h).join (tail275 h) (by decide +kernel)
theorem tail273 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 34844917121250 42259779036984 none :=
  (block273 h).join (tail274 h) (by decide +kernel)
theorem tail272 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 133201879040000 168142227831732 none :=
  (block272 h).join (tail273 h) (by decide +kernel)
theorem tail271 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 882419507200 1118376242907 none :=
  (block271 h).join (tail272 h) (by decide +kernel)
theorem tail270 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 110746880000 140542722417 none :=
  (block270 h).join (tail271 h) (by decide +kernel)
theorem tail269 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4158405120000 5282472379623 none :=
  (block269 h).join (tail270 h) (by decide +kernel)
theorem tail268 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 31757802734375 42035556957933 none :=
  (block268 h).join (tail269 h) (by decide +kernel)
theorem tail267 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1683081640625 2236752485814 none :=
  (block267 h).join (tail268 h) (by decide +kernel)
theorem tail266 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 844931640625 1124341779336 none :=
  (block266 h).join (tail267 h) (by decide +kernel)
theorem tail265 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 31726113281250 42259779036984 none :=
  (block265 h).join (tail266 h) (by decide +kernel)
theorem tail264 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 121006882790000 168142227831732 none :=
  (block264 h).join (tail265 h) (by decide +kernel)
theorem tail263 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 801631588450 1118376242907 none :=
  (block263 h).join (tail264 h) (by decide +kernel)
theorem tail262 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 201215400625 281085444834 none :=
  (block262 h).join (tail263 h) (by decide +kernel)
theorem tail261 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 7555383521250 10564944759246 none :=
  (block261 h).join (tail262 h) (by decide +kernel)
theorem tail260 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4111746235625 6005079565419 none :=
  (block260 h).join (tail261 h) (by decide +kernel)
theorem tail259 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 217911946175 319536069402 none :=
  (block259 h).join (tail260 h) (by decide +kernel)
theorem tail258 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 765764925625 1124341779336 none :=
  (block258 h).join (tail259 h) (by decide +kernel)
theorem tail257 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 28753503371250 42259779036984 none :=
  (block257 h).join (tail258 h) (by decide +kernel)
theorem tail256 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 109397246360000 168142227831732 none :=
  (block256 h).join (tail257 h) (by decide +kernel)
theorem tail255 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 724721489800 1118376242907 none :=
  (block255 h).join (tail256 h) (by decide +kernel)
theorem tail254 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3136386250 4846300773 none :=
  (block254 h).join (tail255 h) (by decide +kernel)
theorem tail253 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 117767332500 182154219987 none :=
  (block253 h).join (tail254 h) (by decide +kernel)
theorem tail252 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 25952984519375 42035556957933 none :=
  (block252 h).join (tail253 h) (by decide +kernel)
theorem tail251 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1375441246025 2236752485814 none :=
  (block251 h).join (tail252 h) (by decide +kernel)
theorem tail250 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 690491655625 1124341779336 none :=
  (block250 h).join (tail251 h) (by decide +kernel)
theorem tail249 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 25927087391250 42259779036984 none :=
  (block249 h).join (tail250 h) (by decide +kernel)
theorem tail248 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 812999750000 1389605188692 none :=
  (block248 h).join (tail249 h) (by decide +kernel)
theorem tail247 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 5385861250 9242778867 none :=
  (block247 h).join (tail248 h) (by decide +kernel)
theorem tail246 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 163578765625 281085444834 none :=
  (block246 h).join (tail247 h) (by decide +kernel)
theorem tail245 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 6142175531250 10564944759246 none :=
  (block245 h).join (tail246 h) (by decide +kernel)
theorem tail244 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 23270085344375 42035556957933 none :=
  (block244 h).join (tail245 h) (by decide +kernel)
theorem tail243 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1233254509025 2236752485814 none :=
  (block243 h).join (tail244 h) (by decide +kernel)
theorem tail242 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 619111830625 1124341779336 none :=
  (block242 h).join (tail243 h) (by decide +kernel)
theorem tail241 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 23246865341250 42259779036984 none :=
  (block241 h).join (tail242 h) (by decide +kernel)
theorem tail240 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 87934052960000 168142227831732 none :=
  (block240 h).join (tail241 h) (by decide +kernel)
theorem tail239 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 582534752800 1118376242907 none :=
  (block239 h).join (tail240 h) (by decide +kernel)
theorem tail238 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 73110245000 140542722417 none :=
  (block238 h).join (tail239 h) (by decide +kernel)
theorem tail237 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2745197130000 5282472379623 none :=
  (block237 h).join (tail238 h) (by decide +kernel)
theorem tail236 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 20733526124375 42035556957933 none :=
  (block236 h).join (tail237 h) (by decide +kernel)
theorem tail235 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1098823412225 2236752485814 none :=
  (block235 h).join (tail236 h) (by decide +kernel)
theorem tail234 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 551625450625 1124341779336 none :=
  (block234 h).join (tail235 h) (by decide +kernel)
theorem tail233 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 20712837221250 42259779036984 none :=
  (block233 h).join (tail234 h) (by decide +kernel)
theorem tail232 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 11154356570000 24020318261676 none :=
  (block232 h).join (tail233 h) (by decide +kernel)
theorem tail231 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 73894016350 159768034701 none :=
  (block231 h).join (tail232 h) (by decide +kernel)
theorem tail230 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 129835575625 281085444834 none :=
  (block230 h).join (tail231 h) (by decide +kernel)
theorem tail229 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4875161471250 10564944759246 none :=
  (block229 h).join (tail230 h) (by decide +kernel)
theorem tail228 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 18343306859375 42035556957933 none :=
  (block228 h).join (tail229 h) (by decide +kernel)
theorem tail227 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 972147955625 2236752485814 none :=
  (block227 h).join (tail228 h) (by decide +kernel)
theorem tail226 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 488032515625 1124341779336 none :=
  (block226 h).join (tail227 h) (by decide +kernel)
theorem tail225 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 18325003031250 42259779036984 none :=
  (block225 h).join (tail226 h) (by decide +kernel)
theorem tail224 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 68812298840000 168142227831732 none :=
  (block224 h).join (tail225 h) (by decide +kernel)
theorem tail223 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 455859296200 1118376242907 none :=
  (block223 h).join (tail224 h) (by decide +kernel)
theorem tail222 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 57212011250 140542722417 none :=
  (block222 h).join (tail223 h) (by decide +kernel)
theorem tail221 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2148238582500 5282472379623 none :=
  (block221 h).join (tail222 h) (by decide +kernel)
theorem tail220 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 16099427549375 42035556957933 none :=
  (block220 h).join (tail221 h) (by decide +kernel)
theorem tail219 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 853228139225 2236752485814 none :=
  (block219 h).join (tail220 h) (by decide +kernel)
theorem tail218 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 428333025625 1124341779336 none :=
  (block218 h).join (tail219 h) (by decide +kernel)
theorem tail217 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 16083362771250 42259779036984 none :=
  (block217 h).join (tail218 h) (by decide +kernel)
theorem tail216 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 60129461510000 168142227831732 none :=
  (block216 h).join (tail217 h) (by decide +kernel)
theorem tail215 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 398338298050 1118376242907 none :=
  (block215 h).join (tail216 h) (by decide +kernel)
theorem tail214 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 99985830625 281085444834 none :=
  (block214 h).join (tail215 h) (by decide +kernel)
theorem tail213 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3754341341250 10564944759246 none :=
  (block213 h).join (tail214 h) (by decide +kernel)
theorem tail212 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 14001888194375 42035556957933 none :=
  (block212 h).join (tail213 h) (by decide +kernel)
theorem tail211 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 742063963025 2236752485814 none :=
  (block211 h).join (tail212 h) (by decide +kernel)
theorem tail210 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 372526980625 1124341779336 none :=
  (block210 h).join (tail211 h) (by decide +kernel)
theorem tail209 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 13987916441250 42259779036984 none :=
  (block209 h).join (tail210 h) (by decide +kernel)
theorem tail208 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 7526345185625 24020318261676 none :=
  (block208 h).join (tail209 h) (by decide +kernel)
theorem tail207 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 398876884175 1278144277608 none :=
  (block207 h).join (tail208 h) (by decide +kernel)
theorem tail206 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1401694275625 4497367117344 none :=
  (block206 h).join (tail207 h) (by decide +kernel)
theorem tail205 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 52631845271250 169039116147936 none :=
  (block205 h).join (tail206 h) (by decide +kernel)
theorem tail204 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 65950539720000 224189637108976 none :=
  (block204 h).join (tail205 h) (by decide +kernel)
theorem tail203 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 109225266150 372792080969 none :=
  (block203 h).join (tail204 h) (by decide +kernel)
theorem tail202 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 27416341875 93695148278 none :=
  (block202 h).join (tail203 h) (by decide +kernel)
theorem tail201 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1029448923750 3521648253082 none :=
  (block201 h).join (tail202 h) (by decide +kernel)
theorem tail200 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 553165029900 2001693188473 none :=
  (block200 h).join (tail201 h) (by decide +kernel)
theorem tail199 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 14658159978 53256011567 none :=
  (block199 h).join (tail200 h) (by decide +kernel)
theorem tail198 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 25755138675 93695148278 none :=
  (block198 h).join (tail199 h) (by decide +kernel)
theorem tail197 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 967072846950 3521648253082 none :=
  (block197 h).join (tail198 h) (by decide +kernel)
theorem tail196 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3630206483700 14011852319311 none :=
  (block196 h).join (tail197 h) (by decide +kernel)
theorem tail195 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 96195790614 372792080969 none :=
  (block195 h).join (tail196 h) (by decide +kernel)
theorem tail194 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 24145848075 93695148278 none :=
  (block194 h).join (tail195 h) (by decide +kernel)
theorem tail193 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 906646022550 3521648253082 none :=
  (block193 h).join (tail194 h) (by decide +kernel)
theorem tail192 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 10490298374200 42035556957933 none :=
  (block192 h).join (tail193 h) (by decide +kernel)
theorem tail191 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3222025 12926067 none :=
  (block191 h).join (tail192 h) (by decide +kernel)
theorem tail190 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 277979379524 1118376242907 none :=
  (block190 h).join (tail191 h) (by decide +kernel)
theorem tail189 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2577620 10382520 none :=
  (block189 h).join (tail190 h) (by decide +kernel)
theorem tail188 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 69774860450 281085444834 none :=
  (block188 h).join (tail189 h) (by decide +kernel)
theorem tail187 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1309978831650 5282472379623 none :=
  (block187 h).join (tail188 h) (by decide +kernel)
theorem tail186 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 10478022077975 42259779036984 none :=
  (block186 h).join (tail187 h) (by decide +kernel)
theorem tail185 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 10467566606850 42259779036984 none :=
  (block185 h).join (tail186 h) (by decide +kernel)
theorem tail184 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 333004697600 1389605188692 none :=
  (block184 h).join (tail185 h) (by decide +kernel)
theorem tail183 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2206048768 9242778867 none :=
  (block183 h).join (tail184 h) (by decide +kernel)
theorem tail182 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 33500931200 140542722417 none :=
  (block182 h).join (tail183 h) (by decide +kernel)
theorem tail181 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1257917548800 5282472379623 none :=
  (block181 h).join (tail182 h) (by decide +kernel)
theorem tail180 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 9789248689775 42035556957933 none :=
  (block180 h).join (tail181 h) (by decide +kernel)
theorem tail179 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 518804933801 2236752485814 none :=
  (block179 h).join (tail180 h) (by decide +kernel)
theorem tail178 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 260447677225 1124341779336 none :=
  (block178 h).join (tail179 h) (by decide +kernel)
theorem tail177 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 9779480509650 42259779036984 none :=
  (block177 h).join (tail178 h) (by decide +kernel)
theorem tail176 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 12678893701200 56047409277244 none :=
  (block176 h).join (tail177 h) (by decide +kernel)
theorem tail175 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 83993583366 372792080969 none :=
  (block175 h).join (tail176 h) (by decide +kernel)
theorem tail174 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 21083004675 93695148278 none :=
  (block174 h).join (tail175 h) (by decide +kernel)
theorem tail173 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 791640130950 3521648253082 none :=
  (block173 h).join (tail174 h) (by decide +kernel)
theorem tail172 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 12128899370325 56047409277244 none :=
  (block172 h).join (tail173 h) (by decide +kernel)
theorem tail171 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 642800385843 2982336647752 none :=
  (block171 h).join (tail172 h) (by decide +kernel)
theorem tail170 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 322695210675 1499122372448 none :=
  (block170 h).join (tail171 h) (by decide +kernel)
theorem tail169 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 12116796574950 56346372049312 none :=
  (block169 h).join (tail170 h) (by decide +kernel)
theorem tail168 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 46364400142800 224189637108976 none :=
  (block168 h).join (tail169 h) (by decide +kernel)
theorem tail167 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 153574602027 745584161938 none :=
  (block167 h).join (tail168 h) (by decide +kernel)
theorem tail166 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 77096700075 374780593112 none :=
  (block166 h).join (tail167 h) (by decide +kernel)
theorem tail165 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2894883470550 14086593012328 none :=
  (block165 h).join (tail166 h) (by decide +kernel)
theorem tail164 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4712715650825 24020318261676 none :=
  (block164 h).join (tail165 h) (by decide +kernel)
theorem tail163 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 249761775263 1278144277608 none :=
  (block163 h).join (tail164 h) (by decide +kernel)
theorem tail162 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 877688491225 4497367117344 none :=
  (block162 h).join (tail163 h) (by decide +kernel)
theorem tail161 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 32956091545650 169039116147936 none :=
  (block161 h).join (tail162 h) (by decide +kernel)
theorem tail160 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 125006841560000 672568911326928 none :=
  (block160 h).join (tail161 h) (by decide +kernel)
theorem tail159 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 6678467950 36076652997 none :=
  (block159 h).join (tail160 h) (by decide +kernel)
theorem tail158 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1676344375 9067272414 none :=
  (block158 h).join (tail159 h) (by decide +kernel)
theorem tail157 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1951282871250 10564944759246 none :=
  (block157 h).join (tail158 h) (by decide +kernel)
theorem tail156 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2488023134925 14011852319311 none :=
  (block156 h).join (tail157 h) (by decide +kernel)
theorem tail155 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 131858809467 745584161938 none :=
  (block155 h).join (tail156 h) (by decide +kernel)
theorem tail154 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 66195054075 374780593112 none :=
  (block154 h).join (tail155 h) (by decide +kernel)
theorem tail153 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2485540466550 14086593012328 none :=
  (block153 h).join (tail154 h) (by decide +kernel)
theorem tail152 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 28492714438400 168142227831732 none :=
  (block152 h).join (tail153 h) (by decide +kernel)
theorem tail151 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 188755047712 1118376242907 none :=
  (block151 h).join (tail152 h) (by decide +kernel)
theorem tail150 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 23689449800 140542722417 none :=
  (block150 h).join (tail151 h) (by decide +kernel)
theorem tail149 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 889508845200 5282472379623 none :=
  (block149 h).join (tail150 h) (by decide +kernel)
theorem tail148 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2294854394325 14011852319311 none :=
  (block148 h).join (tail149 h) (by decide +kernel)
theorem tail147 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 121621364403 745584161938 none :=
  (block147 h).join (tail148 h) (by decide +kernel)
theorem tail146 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 61055706675 374780593112 none :=
  (block146 h).join (tail147 h) (by decide +kernel)
theorem tail145 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2292564478950 14086593012328 none :=
  (block145 h).join (tail146 h) (by decide +kernel)
theorem tail144 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 219835132400 1389605188692 none :=
  (block144 h).join (tail145 h) (by decide +kernel)
theorem tail143 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1456336882 9242778867 none :=
  (block143 h).join (tail144 h) (by decide +kernel)
theorem tail142 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 44231698225 281085444834 none :=
  (block142 h).join (tail143 h) (by decide +kernel)
theorem tail141 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1660844263650 10564944759246 none :=
  (block141 h).join (tail142 h) (by decide +kernel)
theorem tail140 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1244621317275 8006772753892 none :=
  (block140 h).join (tail141 h) (by decide +kernel)
theorem tail139 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 65961719901 426048092536 none :=
  (block139 h).join (tail140 h) (by decide +kernel)
theorem tail138 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 231796248075 1499122372448 none :=
  (block138 h).join (tail139 h) (by decide +kernel)
theorem tail137 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 8703655622550 56346372049312 none :=
  (block137 h).join (tail138 h) (by decide +kernel)
theorem tail136 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 102712437215600 672568911326928 none :=
  (block136 h).join (tail137 h) (by decide +kernel)
theorem tail135 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 340218392129 2236752485814 none :=
  (block135 h).join (tail136 h) (by decide +kernel)
theorem tail134 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 170794617025 1124341779336 none :=
  (block134 h).join (tail135 h) (by decide +kernel)
theorem tail133 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 6413121614850 42259779036984 none :=
  (block133 h).join (tail134 h) (by decide +kernel)
theorem tail132 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 25223235943775 168142227831732 none :=
  (block132 h).join (tail133 h) (by decide +kernel)
theorem tail131 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1336766453561 8947009943256 none :=
  (block131 h).join (tail132 h) (by decide +kernel)
theorem tail130 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 671076343225 4497367117344 none :=
  (block130 h).join (tail131 h) (by decide +kernel)
theorem tail129 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 25198066993650 169039116147936 none :=
  (block129 h).join (tail130 h) (by decide +kernel)
theorem tail128 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 33029903443200 224189637108976 none :=
  (block128 h).join (tail129 h) (by decide +kernel)
theorem tail127 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 54703115544 372792080969 none :=
  (block127 h).join (tail128 h) (by decide +kernel)
theorem tail126 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 6865441350 46847574139 none :=
  (block126 h).join (tail127 h) (by decide +kernel)
theorem tail125 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 257788629900 1760824126541 none :=
  (block125 h).join (tail126 h) (by decide +kernel)
theorem tail124 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 24325684219775 168142227831732 none :=
  (block124 h).join (tail125 h) (by decide +kernel)
theorem tail123 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1289198527001 8947009943256 none :=
  (block123 h).join (tail124 h) (by decide +kernel)
theorem tail122 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 647196547225 4497367117344 none :=
  (block122 h).join (tail123 h) (by decide +kernel)
theorem tail121 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 24301410889650 169039116147936 none :=
  (block121 h).join (tail122 h) (by decide +kernel)
theorem tail120 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 95532023423600 672568911326928 none :=
  (block120 h).join (tail121 h) (by decide +kernel)
theorem tail119 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 316434428849 2236752485814 none :=
  (block119 h).join (tail120 h) (by decide +kernel)
theorem tail118 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 158854719025 1124341779336 none :=
  (block118 h).join (tail119 h) (by decide +kernel)
theorem tail117 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 5964793562850 42259779036984 none :=
  (block117 h).join (tail118 h) (by decide +kernel)
theorem tail116 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 22837162977500 168142227831732 none :=
  (block116 h).join (tail117 h) (by decide +kernel)
theorem tail115 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 302577685025 2236752485814 none :=
  (block115 h).join (tail116 h) (by decide +kernel)
theorem tail114 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 151898430625 1124341779336 none :=
  (block114 h).join (tail115 h) (by decide +kernel)
theorem tail113 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 5703593741250 42259779036984 none :=
  (block113 h).join (tail114 h) (by decide +kernel)
theorem tail112 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3116390641700 24020318261676 none :=
  (block112 h).join (tail113 h) (by decide +kernel)
theorem tail111 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 41290166687 319536069402 none :=
  (block111 h).join (tail112 h) (by decide +kernel)
theorem tail110 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 145097880025 1124341779336 none :=
  (block110 h).join (tail111 h) (by decide +kernel)
theorem tail109 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 5448241676850 42259779036984 none :=
  (block109 h).join (tail110 h) (by decide +kernel)
theorem tail108 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 20569625374775 168142227831732 none :=
  (block108 h).join (tail109 h) (by decide +kernel)
theorem tail107 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1090137095201 8947009943256 none :=
  (block107 h).join (tail108 h) (by decide +kernel)
theorem tail106 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 547264792225 4497367117344 none :=
  (block106 h).join (tail107 h) (by decide +kernel)
theorem tail105 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 20549100019650 169039116147936 none :=
  (block105 h).join (tail106 h) (by decide +kernel)
theorem tail104 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 77444404985600 672568911326928 none :=
  (block104 h).join (tail105 h) (by decide +kernel)
theorem tail103 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 128261054152 1118376242907 none :=
  (block103 h).join (tail104 h) (by decide +kernel)
theorem tail102 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 16097232050 140542722417 none :=
  (block102 h).join (tail103 h) (by decide +kernel)
theorem tail101 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 604430681700 5282472379623 none :=
  (block101 h).join (tail102 h) (by decide +kernel)
theorem tail100 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 150323653775 1389605188692 none :=
  (block100 h).join (tail101 h) (by decide +kernel)
theorem tail99 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 7966765961 73942230936 none :=
  (block99 h).join (tail100 h) (by decide +kernel)
theorem tail98 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 483931420225 4497367117344 none :=
  (block98 h).join (tail99 h) (by decide +kernel)
theorem tail97 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 18171012091650 169039116147936 none :=
  (block97 h).join (tail98 h) (by decide +kernel)
theorem tail96 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 68215231823600 672568911326928 none :=
  (block96 h).join (tail97 h) (by decide +kernel)
theorem tail95 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 225951959849 2236752485814 none :=
  (block95 h).join (tail96 h) (by decide +kernel)
theorem tail94 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 113431194025 1124341779336 none :=
  (block94 h).join (tail95 h) (by decide +kernel)
theorem tail93 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4259197712850 42259779036984 none :=
  (block93 h).join (tail94 h) (by decide +kernel)
theorem tail92 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 16171865827100 168142227831732 none :=
  (block92 h).join (tail93 h) (by decide +kernel)
theorem tail91 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 214266795281 2236752485814 none :=
  (block91 h).join (tail92 h) (by decide +kernel)
theorem tail90 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 107565070225 1124341779336 none :=
  (block90 h).join (tail91 h) (by decide +kernel)
theorem tail89 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4038932191650 42259779036984 none :=
  (block89 h).join (tail90 h) (by decide +kernel)
theorem tail88 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2187619727300 24020318261676 none :=
  (block88 h).join (tail89 h) (by decide +kernel)
theorem tail87 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 934985513 10307615142 none :=
  (block87 h).join (tail88 h) (by decide +kernel)
theorem tail86 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3285634975 36269089656 none :=
  (block86 h).join (tail87 h) (by decide +kernel)
theorem tail85 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3824514427650 42259779036984 none :=
  (block85 h).join (tail86 h) (by decide +kernel)
theorem tail84 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 5035343219616 56047409277244 none :=
  (block84 h).join (tail85 h) (by decide +kernel)
theorem tail83 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 833938138572 9319802024225 none :=
  (block83 h).join (tail84 h) (by decide +kernel)
theorem tail82 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 104662290675 1171189353475 none :=
  (block82 h).join (tail83 h) (by decide +kernel)
theorem tail81 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 157197459798 1760824126541 none :=
  (block81 h).join (tail82 h) (by decide +kernel)
theorem tail80 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 121133710751 1389605188692 none :=
  (block80 h).join (tail81 h) (by decide +kernel)
theorem tail79 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 160494356561 1848555773400 none :=
  (block79 h).join (tail80 h) (by decide +kernel)
theorem tail78 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 9749032705225 112434177933600 none :=
  (block78 h).join (tail79 h) (by decide +kernel)
theorem tail77 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 14642553367266 169039116147936 none :=
  (block77 h).join (tail78 h) (by decide +kernel)
theorem tail76 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 18687182989632 224189637108976 none :=
  (block76 h).join (tail77 h) (by decide +kernel)
theorem tail75 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 773728518486 9319802024225 none :=
  (block75 h).join (tail76 h) (by decide +kernel)
theorem tail74 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 194211525675 2342378706950 none :=
  (block74 h).join (tail75 h) (by decide +kernel)
theorem tail73 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 291695875398 3521648253082 none :=
  (block73 h).join (tail74 h) (by decide +kernel)
theorem tail72 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3409968103424 42035556957933 none :=
  (block72 h).join (tail73 h) (by decide +kernel)
theorem tail71 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2258993938432 27959406072675 none :=
  (block71 h).join (tail72 h) (by decide +kernel)
theorem tail70 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 283512012800 3513568060425 none :=
  (block70 h).join (tail71 h) (by decide +kernel)
theorem tail69 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 425820684288 5282472379623 none :=
  (block69 h).join (tail70 h) (by decide +kernel)
theorem tail68 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3317364179900 42035556957933 none :=
  (block68 h).join (tail69 h) (by decide +kernel)
theorem tail67 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 87905872978 1118376242907 none :=
  (block67 h).join (tail68 h) (by decide +kernel)
theorem tail66 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 22065018025 281085444834 none :=
  (block66 h).join (tail67 h) (by decide +kernel)
theorem tail65 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 828513488850 10564944759246 none :=
  (block65 h).join (tail66 h) (by decide +kernel)
theorem tail64 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1088340001332 14011852319311 none :=
  (block64 h).join (tail65 h) (by decide +kernel)
theorem tail63 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 720990165126 9319802024225 none :=
  (block63 h).join (tail64 h) (by decide +kernel)
theorem tail62 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 180973812675 2342378706950 none :=
  (block62 h).join (tail63 h) (by decide +kernel)
theorem tail61 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 271813500918 3521648253082 none :=
  (block61 h).join (tail62 h) (by decide +kernel)
theorem tail60 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 459013154852 6005079565419 none :=
  (block60 h).join (tail61 h) (by decide +kernel)
theorem tail59 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 304081417486 3994200867525 none :=
  (block59 h).join (tail60 h) (by decide +kernel)
theorem tail58 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 534286642225 7027136120850 none :=
  (block58 h).join (tail59 h) (by decide +kernel)
theorem tail57 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 802471476786 10564944759246 none :=
  (block57 h).join (tail58 h) (by decide +kernel)
theorem tail56 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3142370861711 42035556957933 none :=
  (block56 h).join (tail57 h) (by decide +kernel)
theorem tail55 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4163438785121 55918812145350 none :=
  (block55 h).join (tail56 h) (by decide +kernel)
theorem tail54 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2090107264225 28108544483400 none :=
  (block54 h).join (tail55 h) (by decide +kernel)
theorem tail53 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3139235253906 42259779036984 none :=
  (block53 h).join (tail54 h) (by decide +kernel)
theorem tail52 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4096582164288 56047409277244 none :=
  (block52 h).join (tail53 h) (by decide +kernel)
theorem tail51 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 678463404696 9319802024225 none :=
  (block51 h).join (tail52 h) (by decide +kernel)
theorem tail50 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 85149642150 1171189353475 none :=
  (block50 h).join (tail51 h) (by decide +kernel)
theorem tail49 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 127890449964 1760824126541 none :=
  (block49 h).join (tail50 h) (by decide +kernel)
theorem tail48 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 8204793477 115800432391 none :=
  (block48 h).join (tail49 h) (by decide +kernel)
theorem tail47 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 10870822347 154046314450 none :=
  (block47 h).join (tail48 h) (by decide +kernel)
theorem tail46 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 22770164175 323086718200 none :=
  (block46 h).join (tail47 h) (by decide +kernel)
theorem tail45 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 34199633358 485744586632 none :=
  (block45 h).join (tail46 h) (by decide +kernel)
theorem tail44 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3847609120848 56047409277244 none :=
  (block44 h).join (tail45 h) (by decide +kernel)
theorem tail43 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 637229250966 9319802024225 none :=
  (block43 h).join (tail44 h) (by decide +kernel)
theorem tail42 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 159949209675 2342378706950 none :=
  (block42 h).join (tail43 h) (by decide +kernel)
theorem tail41 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 240235612038 3521648253082 none :=
  (block41 h).join (tail42 h) (by decide +kernel)
theorem tail40 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3714000741933 56047409277244 none :=
  (block40 h).join (tail41 h) (by decide +kernel)
theorem tail39 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 4920811520163 74558416193800 none :=
  (block39 h).join (tail40 h) (by decide +kernel)
theorem tail38 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2470319472675 37478059311200 none :=
  (block38 h).join (tail39 h) (by decide +kernel)
theorem tail37 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3710294734518 56346372049312 none :=
  (block37 h).join (tail38 h) (by decide +kernel)
theorem tail36 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 14331013257168 224189637108976 none :=
  (block36 h).join (tail37 h) (by decide +kernel)
theorem tail35 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1186729285203 18639604048450 none :=
  (block35 h).join (tail36 h) (by decide +kernel)
theorem tail34 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 595755486675 9369514827800 none :=
  (block34 h).join (tail35 h) (by decide +kernel)
theorem tail33 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 894794567958 14086593012328 none :=
  (block33 h).join (tail34 h) (by decide +kernel)
theorem tail32 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 10268931550271 168142227831732 none :=
  (block32 h).join (tail33 h) (by decide +kernel)
theorem tail31 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 13605672207281 223675248581400 none :=
  (block31 h).join (tail32 h) (by decide +kernel)
theorem tail30 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 6830246770225 112434177933600 none :=
  (block30 h).join (tail31 h) (by decide +kernel)
theorem tail29 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 10258684719666 169039116147936 none :=
  (block29 h).join (tail30 h) (by decide +kernel)
theorem tail28 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 5600306501888 96081273046704 none :=
  (block28 h).join (tail29 h) (by decide +kernel)
theorem tail27 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 7479884104 128845189275 none :=
  (block27 h).join (tail28 h) (by decide +kernel)
theorem tail26 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 6571269950 113340905175 none :=
  (block26 h).join (tail27 h) (by decide +kernel)
theorem tail25 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 305961154212 5282472379623 none :=
  (block25 h).join (tail26 h) (by decide +kernel)
theorem tail24 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 9321038881751 168142227831732 none :=
  (block24 h).join (tail25 h) (by decide +kernel)
theorem tail23 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 12349775537561 223675248581400 none :=
  (block23 h).join (tail24 h) (by decide +kernel)
theorem tail22 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 6199768243225 112434177933600 none :=
  (block22 h).join (tail23 h) (by decide +kernel)
theorem tail21 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 9311737903746 169039116147936 none :=
  (block21 h).join (tail22 h) (by decide +kernel)
theorem tail20 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 297085249957344 5604740927724400 none :=
  (block20 h).join (tail21 h) (by decide +kernel)
theorem tail19 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 12300587543937 232995050605625 none :=
  (block19 h).join (tail20 h) (by decide +kernel)
theorem tail18 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 6175075149825 117118935347500 none :=
  (block18 h).join (tail19 h) (by decide +kernel)
theorem tail17 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 9274650128082 176082412654100 none :=
  (block17 h).join (tail18 h) (by decide +kernel)
theorem tail16 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 304874906250 5790021619550 none :=
  (block16 h).join (tail17 h) (by decide +kernel)
theorem tail15 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 323151675 6161852578 none :=
  (block15 h).join (tail16 h) (by decide +kernel)
theorem tail14 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 19629451875 374780593112 none :=
  (block14 h).join (tail15 h) (by decide +kernel)
theorem tail13 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 737061063750 14086593012328 none :=
  (block13 h).join (tail14 h) (by decide +kernel)
theorem tail12 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 68606551367268 1401185231931100 none :=
  (block12 h).join (tail13 h) (by decide +kernel)
theorem tail11 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 22724814276087 465990101211250 none :=
  (block11 h).join (tail12 h) (by decide +kernel)
theorem tail10 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 45397730926875 931980202422500 none :=
  (block10 h).join (tail11 h) (by decide +kernel)
theorem tail9 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 22724814276087 466595687450200 none :=
  (block9 h).join (tail10 h) (by decide +kernel)
theorem tail8 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 17134523117982 352164825308200 none :=
  (block8 h).join (tail9 h) (by decide +kernel)
theorem tail7 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2730127956477 56273241095800 none :=
  (block7 h).join (tail8 h) (by decide +kernel)
theorem tail6 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 1815909237075 37478059311200 none :=
  (block6 h).join (tail7 h) (by decide +kernel)
theorem tail5 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 2727403704342 56346372049312 none :=
  (block5 h).join (tail6 h) (by decide +kernel)
theorem tail4 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 503534321961600 10985292218339824 none :=
  (block4 h).join (tail5 h) (by decide +kernel)
theorem tail3 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 833938138572 18266811967481 none :=
  (block3 h).join (tail4 h) (by decide +kernel)
theorem tail2 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 104662290675 2295531132811 none :=
  (block2 h).join (tail3 h) (by decide +kernel)
theorem tail1 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 3929936494950 86280382200509 none :=
  (block1 h).join (tail2 h) (by decide +kernel)
theorem tail0 (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Span axis C7.offers (terms atoms) 92767437285719 2065149444960000 none :=
  (block0 h).join (tail1 h) (by decide +kernel)

theorem radial (h : Smaller.Eligible axis (Double.budget C7.offers) (terms atoms)) :
    Smaller.Majorizes axis (Double.budget C7.offers) (terms atoms) :=
  (tail0 h).fits normalized (by decide +kernel)

end LJ.Price9
