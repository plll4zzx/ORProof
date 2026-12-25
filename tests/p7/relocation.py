"""Exact source pairs for replaying the public studies before the docs split and fixed-decision development.

Live checks always use the new freeze. Only historical receipt comparison
uses these pairs. A third revision must never inherit either identity.
"""
from pathlib import Path

from tests.p7.evidence import compare, read_report, require

PREVIOUS = "5646235970dc27bb77f21eccef8b205180aef7436cd5c9059061a76252bb350d"
CURRENT = "ef8778e9e3503782f55a5bd28572cd9a93ad806db4d4c8f0b706c313a0d995e0"
M414_PIN = "ef6537a6fe886f2592c22508820cedd727eafe579ffb3458da1031fcca55fbee"
M3_HOST_PIN = "7e01d65256bb7a2ec1c56acdec3ec931a288ac5c44f7f3df8d80ee05cc40bdec"
M3_TRANSFER_PIN = "b0fec8e39a7537e424b3e98194c54e5fc23c8a88a271e1e036d8345cb4865de9"
M3_COVER_PIN = "7ea778b9db7ab37603541e09d5b85a63bc545c76346e4d36ae79ba39491e54d3"
SERIES_PIN = "51f0ba93289d7734ecb800b87678e9cc92b3225782ed01fb034bcb2fbda6af04"
LAUNCH_PIN = "0a6c23b9f49596943793930b89907b73d6b7230467fa93ce71bd5e7ec8d5f9f8"
COMPOSE_PIN = "076b7c3249dcfc477b25c624d087cddce9762ae0952dcf33acc519829ebf3e0e"
PREVIEW_PIN = "77fb3aad9832d18622b9f5c8f6f28c96aab60a6403bbc3497777284fe4c7ec56"
HAMMING_PIN = "d01eec34cf9b5de9edf63741bd5ff1d6e6ed2e7849dd35d7ee63f39cf94b891a"
QUEUE_EXEC_PIN = "1628f71f514efed33e3a73ca3b36354806ab1884f5657630fdc67ad5731dd06e"
REPLACEMENT_PIN = "45eccd0463091672c3e608bbc78de361ea8d25093e232a5f62e233011b26e5d4"
QUEUE_SOURCE_PIN = "a40a11c933e61e5e833d62eb558a235e8394d904c366813fa4c5b0639cff1859"
REPLAY_TESTS_PIN = "063b8a7d8d1ea9c9d3b76c82a8f27b9ecb79ab5c9f6cca00c05f76f0f1c4b2fe"
ARRAY_FACTS_PIN = "91f1b1141102cc783668711440bf2b944a4f6cf289b0f9349b4871fdc6ddb46f"
LOCAL_RANGES_PIN = "30bd2bee274c81aac29da91249a28b7518f6938eca2759e947c31cb324b1128e"
FAMILY_REUSE_PIN = "7a35598507dd95a07f6bec2b34ee8f7e0f1866d9af0b17e9795d73e125ec204b"
INDIRECT_GOALS_PIN = "6c320d8c67b055c207c17bcb390c1bba862c6e7412fb4806f18e9e461dd700ee"
BRANCH_GOALS_PIN = "4320fc9ec390ded4827c42dd6137ce7b2c08b894d85ae1d2a979750ac6521996"
STACK_AGGREGATES_PIN = "3f6c7f9be7ec20e55cb022eb96a3dc847a70da29d1c1225cdfe8b5601df23071"
RATIO_GOALS_PIN = "2af1bb0659e8d02751a78f7a42952f49dc2e5cadf61efdd44d5846a1d68e554d"
SOURCE_GOALS_PIN = "b9693713b99886e83cf0a0ec49c2a89f7a359380a9de0be74c115c7f8053441f"
FAMILY_GRAPH_PIN = "cbc82ef5545b54b23351557c5059fff2d733b2113c31c0934d369146eebe90d2"
M2_LEDGER_PIN = "3577145a964ddbe99d1658bae0aa9bceca997d1af97da10f413956a262a60555"
NEIGHBORHOOD_REVISIONS_PIN = "908c68d3e13563b5a91da9b5cb08a56f91d1f51372ce50966987c44e79e10b49"
TABLE_WORK_PIN = "743ecc4e20b9c2f191cbb5a33494142940a57ca9b0b9027e9d10c54aa0f05965"
EXACT_COMPARISON_PIN = "52b6af85c55a106b52a57505f7237c3eab4bf1c11b8dfe813f4a7a42f6d6dad4"
FAMILY_REVISIONS_PIN = "6a9c0390d31013e1c588eb294071ae9d3ec9733560c6a7660107d78c3f757eaf"
STACK_REFINEMENT_PIN = "b3640cb0071a8fc3c16b1dcbe517505dc55a28f78715474e36b760f8b66779f8"
PREFIX_COMPARISON_PIN = "52d9d15057e4ef37932019f6af10fc6ee5ef2859b048d2a6f79068a0fafcdd55"
VECTOR_FOLD_PIN = "0d37b744d1ff422d5202e173037d8e88d6f74c39e6ef94618864e64a9a708bb9"
FAMILY_COST_PIN = "6348bced6a302e4851581b92f6470765bc0fd95e3f4f176983905797baeff2cc"
STACK_PATHS_PIN = "f496441bc5603735c18785602c613d75ed764fb9e8a102bf7d43ca6b348ec57c"
STACK_EXECUTION_PIN = "eeba8311d47e9b3f9a8e49bc2efb650d921c4d222524521f2debd6c505962dc2"
PATH_EXECUTION_PIN = "f8e3c63b6f479cedcc15426de5994c908353c282109bd4e5980c264f1ba1bf05"
OBSERVATION_TIMING_PIN = "6fc995f6b87493a3f657f8714d6b324768f6ff8d929fbce2751ced4ebcdddc08"
BENDERS_PIN = "3664281c874dd6fe9a761a893a8c3332b522f578ebc37195e3b0e209f3b749ac"
BELLMAN_PIN = "22f5c67eb0e02245c722218c73e5f6d02d94f6269031a9b466aedf05f8b33f21"
HISTORY_POLICIES_PIN = "564c723e93e7a9ae12f9a375d4a8e910cd3bfbe8c335d5b062328ff95f5de5f3"
REAL_BOUNDS_PIN = "6f3e8d4615f3408824098497200aa8733c105240bfe5a2232fe392daede59f26"
DESCENT_PIN = "138049bcfab529813f277e20d228e15527a7554910eb06883f1ae8f02769a167"
QUEUE_WORK_PIN = "b27b70129ed92fe2dfc9cd0ff5f2e76e07d6d745887c510d9d95cd313cd63030"
RETENTION_BACKUP_PIN = "da9d46685e6729a058a0b07b2bd4b9255441e59df75a58400c8188fce8c7a89e"
RETENTION_DELIVERY_PIN = "dff8490f9ac9b7c4eaf68ba11df50405106f1ccf1b4e9695339d403f366f41cb"
RETENTION_REVIEW_PIN = "9c440e05d215784cd9fb9888443ee2b982bf39b2009a2ab4810cce5cd2838945"
GRANT_LOCK_PIN = "fd7bc84500d6b409f92d372f1fa1d6fd22fd945f411c9a4caceab109cff27437"
EXPIRY_PIN = "5a0fd19bdfd041ec46c5a6e3c8cb00dcd21c8e1efaf0706eb0606ed9de3e6cbd"
CLOSE_NINE_PIN = "dd5e5e0bf8fa160267901a059a5208bd1fba0d881ca90370280eda0b3d267286"
RETENTION_PIN = "e0c021abb22c2892fba2a07ca5f5ca74fa8067e0deda0abeb03a74dd977e845c"
CLOSE_EIGHT_PIN = "e5d8424b767047da5434861a8782ea37c2f0fee33ac38e73a49817d99f72dcf4"
CLOSE_SEVEN_PIN = "c0259fa7dd2a138973cfd71e9b09367f1236cfe27c443338a73a330a979540e4"
CLOSE_SIX_PIN = "43d5f17cb49682935dccc0d324aa79e0527a5a9bd771a299dac797de870a1650"
CLOSE_FIVE_PIN = "8d28ee3a0d0610567941a91f091d9c64b7b0317084948718655bf9f6a07f7a22"
CLOSE_FOUR_PIN = "322ba2bea508226e95828c3433e393a32ede353a8381d71923a23402fba0c0d2"
CLOSE_THREE_PIN = "e2b3529d061e1341d7f5dd62414080f909338030239800398d936f86cc841159"
CLOSE_TWO_PIN = "0b0d688ec285045fdb63d21e7841a1d5ee07c43743e71acfd6d5bfd1fb1e2e64"
CLOSE_ONE_PIN = "9b27b1f3131039b00283a0a9df1ed2385bc0a3fc36042929e6252eae1f3b1d32"
COST_PREFIX_PIN = "9b22e3b45c3dd4797272f9ba165f10761da317421fb0781dca8e75ebfff51fd8"
MEASUREMENT_RATES_PIN = "3054b39f38ca4735b446344252346e4d05ef6755247719ca6200b9e08417e98b"
TRAINING_CONTACTS_PIN = "a0d9d582e2c976b33d66423dbc1cc5f0a917eff106bdaff85e74fbcc57c197c0"
EMPTY_KEYS_PIN = "cd28976b13f0920cbfe0331a6a43b2c0d07c6be86c2f943774b0a9c26915035f"
KEYED_OPTIMUM_PIN = "f6f0e9159f9b4279406eea1bc8210b3ad2405bd75d72ce3505aeeb30b1e67d75"
PRIOR_STATUS_PIN = "69b2c86e9bc65a80a50626055890415c30f9abc5a3ba9a215d54b4a2e97ac9c4"
KEYED_TYPES_PIN = "1297e46d97c39990010d89fcc65b95e1303c4c82de14f2e2c902629c7a8a4875"
PAIRED_TIME_PIN = "a4f5156f42a653d2e195eb4945d51c0a7bc46a9dd5153a717294c8631efb1624"
REVISION_SOURCE_PIN = "4cd628b421fd16448d0c249cb8c530051c67bff9b74383821c75d157bb59f094"
KEYED_RATIONAL_PIN = "af02b37690aa82ec61e7d6b4655a099047830f282a88fa5764e2e45d6f26cf86"
KEYED_DOMAIN_PIN = "73f92500651d596492fcf8dfb2035f121916ec4b14292c052bb2275443790b67"
SCALE_REGISTRATION_PIN = "3754ceb4516d554a956a94e1dbea0a260f810f0c6ff5e49f710f98fd057cd09e"
VECTOR_CLAIMS_PIN = "6def1f4448d211093144edb61d1c272505a2f1139c0d663bdd6accfc0ef3d32c"
TRANSLATION_FIELDS_PIN = "f92c05e2904c26ff2d30f8a772ea394dcbd09f04b35efb0e001c6221cc674e1d"
REPLAY_DIFF_PIN = "1afe10d44d66e8943f4a259dc9b42227c16b101fec8b369847c5b5cc52c9fa5e"
KEY_VISITS_PIN = "88484718ca55527fe72e932994dcb5e0f65c5a5625270cffbd41569ca933934c"
CONTACTS_PIN = "8df6d87bd319ddc0dad781ba8177ddcb7fd04c3a93e61fb61adbbb17245a5514"
DELIVERY_JSON_PIN = "afb49cbbb8c41ad9ed1d9675aa9a67a22aa46404d2114d4393f5d634a6119606"
DELIVERY_ARCHIVE_PIN = "3c0760daf7eda9177b7138d2e86c5d2798dc08ef7603a0e34f94219f578abeb2"
OUTPUT_CLAIMS_PIN = "5163f2d15f758265d32a43ddf2412b7a159cb6179e43afb240d92702427f7d26"
EXPECTED_PIN = "620bdae8f32248a4d92ce3be1522fc1a2cd083d405507e9e1c9a2de91d4d4d91"
COST_SCANS_PIN = "49b610c14a365fdeef87f7dd09251d06d643d7e6d2ef146bd108c0c4d021a61b"
EXCHANGE_LIMITS_PIN = "8ac223dd2f19d0c4bec070a9ebf656f8f3b8f54c7cbed0fac930e109834fee4e"
METERED_PIN = "b57699c070e5cd420003f587067cfff24211386f7be03b261c401f862628459f"
KEYED_PIN = "a9bad3d0d08e3ced6e4954b477cac743c5441f901d2722260b3d33f4ed8593ad"
DELIVERY_LINK_PIN = "730c07502fc27c375ccd3d948094580d5669e37ea1b90c6c6d4a7cc2ccc9a0d0"
FIXED_EVENTS_PIN = "e6b31626396b73c3c79795034386bc17679dea5e3244892a9e712b07e0e8cb95"
TRANSITION_PIN = "eb7a84bad0aa37b254f25fbf50b117ee9466afebf589a9028a699eda6fc1bf60"
CONFLICT_PIN = "9edd7b511defad9ee59fa6abb517cda1d2c8902eceb3ed6c9448f3b35abf7ff5"
JSP_PLATFORM_PIN = "5d950d7eae3f8e9c6ef258da022113030189f92e3e07c33c610494b512d86b9a"
BOX_EXCHANGE_PIN = "857e3a8e9143841be51b86cc458da3b844b4e5ccfaf1b2859ef38ebe8ab6cc08"
REVISION_ARCHIVE_PIN = "09d791c1fd4616d122667919913a3524e61c01ff9d620b8ebb9e17240f270fcb"
GATE_REPAIR_PIN = "a6916e11b83127ae8a29cf3687a8cf7b2606f360e2ce733d3f45c3acc077bde7"
LIVE_GRANT_PIN = "4469750f40279d6bccfb300f5430d3c3adc2a713526168ad8fad61feed44faf5"
MATHLIB_TEST_PIN = "e6b2c54e405d9fe65eb5cb6867915558626745ae3d3b2fe752b43aead9c8e82b"
NAMED_PIN = "879f9abf8708e1f611d4909ab03f27ba96a87f34d9ff2a4d7d324479045586cb"
EXTENSION_PIN = "2865489e57fa1f699006a712e65ec55f324808d1b28e1151f4d06145990f2460"
REPAIR_PIN = "26850a34079cdd17194504115e73e49aa70e82a2cc9f33900da102f19735e62e"
INTENT_PIN = "536a7e8cb32b11a8c7a52d5d871dea595b710291a3ad80928c89b860a886ecbc"
SOURCE_ORDER_PIN = "08b9cd54edf9795620205a0470d9b89c1526b830902e7059877722b7e7c913ae"
DYNAMIC_PIN = "6bcc57605e2a0022c166ce2c82319c9cd8d1697f64fda235ee66a09cda08bb81"
PAIRED_PIN = "74b32bda1fdec62f900b3a689467e13cef11e0c61d6fd482d3bdb132e16e3a10"
WITHDRAWAL_PIN = "633607ec966ec7dc74ebc1bfe6fa7954857644c4144687c501201e5a2182eda3"
UNIT_ORDER_PIN = "11915f74e96cacb00a97a08ee9e8ae6b255a5e67c0d37a020d741af1765993a9"
COST_REVIEW_PIN = "8fc86f2a80cec292d906c716425b59136573e2cfd4fe4eb2639d8a2acb51c931"
PLATFORM_PIN = "8d95a1a8b23ef98b073223604e4b2cbc1c8055724303f392c6cb42cb8a6146a5"
MEASUREMENT_PIN = "c10b27cebefe6aa43b6119dc647e85d9b17f277333d13c26df3edf41b3dfa242"
FINITE_PIN = "845c39431c1f692cc8867adcc2ecc57fc6c3cdbcc45e328299180b88fa1470f2"
REACH_PIN = "ee5efed20b8a891eebb10de04609ce6c6bb57cc41fd66a75ea1273b72fd56dae"
SINGLE_OPEN_PIN = "bf8fe22c06f3f8ed097a5148bd8313a9448fe3a8884b9bf1ac194af523300a89"
COST_PIN = "995830bf668eb69a93bd08af0b01bd3638fd22f691ecd5e17b90ed91a167f651"
ORDER_PIN = "a9cfd476d5b4197e3aa3d8c33cafd627d944e3ae7012c976a3e3bba4b31fc756"
VECTOR_DOMAIN_PIN = "bae9d0bc4d6a4725da8a1fcfb5ab71ddd4f91719085bdb53c654f5b6d2432669"
DOMAIN_PIN = "33db15754907b576899c6b90c2af99a63846a4cddc3c57673d23cb05bcdd4230"
HANDOFF_PIN = "2c51249366e3e6eea20b125715c4a221a8da9b2fbda26459915552b667691d33"
BRANCH_CLIENT_PIN = "c1a0ab9fd9d5844a721aed62f00718f6b0bb05080927c4ed35b9be5d54dd7c7d"
TASK_DIAGNOSTIC_PIN = "6976343a8620ec6e3662a6abae5be47e6cc26ab8578e4378cca17a490883aa0a"
AGENT_HOST_PIN = "6a5f367f7a0c0cee5dfd0f59d77ef5a01019c8427077d6b750fcf7be18cf63eb"
PRIVACY_PIN = "53b6e040f7cad9c9ca0a73fad2ba9b8e956f2a708f1e8aa22afb07ba772ae158"
DISCOVERY_PIN = "62e35c2a6e7b481720ea65b4c53024f099d32ea6beaed0668a4aca0434d8a36d"
REGLOG_PIN = "2793edb2c56575bbc0488699726ee8991a43fa4d75b50982f694c871fa1153cb"
RECOURSE_PIN = "f1044a8c5e57bfc772545694bd982f028aa352090cb79b81a3481a6c545c1ecd"
INFORMATION_PIN = "30a757d526bc6b6a8d4a863301b1658407b5a11effeedbcca895529babbdd3c5"
GATE_PIN = "1cdbe257c4f963e64092e206305ef69d75acc75140375d7ab8ff95d79a4a4114"
PATH_AUDIT_PIN = "918807c2626ed918fa3f73dc925489799f7ee33fe62a15a6150e013b1d0adaa7"
REVOCATION_PIN = "5e51d7831a8a53b9f523576d495eb3f30bd75a937372ff01be155d93c6a227dd"
AUDIT_PIN = "062aeb9a489c45e8c418c29ffa7b83b6fb4429f6d9d200f03a4d3713e3fb1fb0"
WIRE_PIN = "420bad2dca7fa151b57511577cebb644f9fabd97f47ba7214c403af0a186eab5"
POLICY_PIN = "a56228b22171d14aa27420d9f6ec1f66bcf8bd31ea268270928e2c53dfdda653"
ENCLOSURE_PIN = "02f7b60a9bc8583a2201f2fe4f5a847660087f32c6bac8381e911703d3337e54"
SOUND_PIN = "5907a403af9e029915b922f0895f1698cf83d5d491dbe0480f7c27bb057ccb40"
QUEUE_PIN = "47fddf2cfcd4a47712ee07ba490b20211b86fc4b14c21552d4425815b448bfa8"
FRONTIER_PIN = "cbef878083a084e92a2c2669528d04f0715d7b438c8bcf3661a5f43262ba0162"
CHANGE_PIN = "13fd764ec6d81761ee98703ccf4a0d4bcf209270b77e78ed468a4c67b54516bd"
MONITOR_PIN = "c525afcbd027bdc8383788f15f27a8f71a63e7424a77924f8037bc20b3000c11"
CUT_PIN = "234daa3bc247adc6866c42dfe6439f26e7002572b730c2dcac99ba31713a48c9"
SURFACE_PIN = "50e1e557fd847c5a0dd92f007fce8ff52b1070eb38722096e67b1394586ae76a"
STRUCTURED_PIN = "ac433c040e8d87eac7343933e8340dc43cc1bbd2b83f7aab1dfa4f0c2571fdf3"
TABLE_PIN = "e30ba51db4b1b2606266608466f7900a4b84f90a3c7e557435a6bf4a7a304241"
M1_REVIEW_PIN = "68edbdb99c0d894b464bb0c6b048d8131516e8342e867a810053b44c731da665"
FRAMES_PIN = "52dbc0001328b2e52a17402877df11883929cb476cb1a287bf2a253b7c82f0f0"
STOP_PIN = "064716c170e541234854486205f2359146f9355f68db290e6de3635656de39f9"
REGRESSION_PIN = "32b977ade6074d0f2551be201111d6985d758739099503c03ac2b65971e9d8b6"
DIMENSIONS_PIN = "4712a857ba6868d18b5114104c9bdd0c8a61c739398c34392a79f0b29ce447c1"
GUARD_PIN = "2e1bc13d05c01805b20adcccaf666e5f1140bee1d4ee1eda85b5afa7b41336ab"
LOCAL_PIN = "49eacb56e619eae36f3a376382f2b4bdd915ebea7fcc9deef93a3bc48d4d2529"
INPUT_PIN = "eb05ffd63bf07e9b2ff551999afc0cc6fea098c23a027f5a4eeb65882a5f74a0"
SCOPE_PIN = "aa7e47b2d8f5192e82cf3a1022c39346408efccf1af72b707fcfb1a0b4c8d201"
TASK_PIN = "0ac3d621d052eb391fb7476f02612755b5b3d63d70f8253a104959f3f6852403"
STRICT_PIN = "33e575d8f4ae272d63da72946fc21dfea0afc03eee70b020043185443fee24ef"
METHODS_PIN = "95010b6355b553d6cf8ad19761958a915277cc3d9128af99bb5e41c89be81f15"
LINK_PIN = "3a51e75a1a09975a7a4a3d6082e60d0bab26e96470a951b7a244c9cd2d768760"
FACE_PIN = "101f1d5cf4d420f69d3a715a9f3990bea7fb9ee0bc69c3f81185c70f32f14a58"
TRIAL_PIN = "eaea7079aa5fb7258d9ef5051e07e56eaa79a29d04519c4a3346e6e392d87920"
AGENT_PIN = "d34989aefa74817b4504c03838465e061d748509d5e96a7b4053bd35f6b85cce"
REVIEW_PIN = "5deca7c9b8b549de0d5c1d98d878320468527ea5ab533b78140be9b40d457eab"
BRANCH_PIN = "2d102a9249691984e9f24f8e3bde115f866ce0a662e499d210d30d3b1a3fcd50"
SYMBOLIC_PIN = "c4a76a231ffb2791945d3416bb9d9b59b1eebff1b825198a9fc463b34f022fec"
MPS_PIN = "688a54337c010a943bbe8e0b008f2d913190fae36e3224c72d12a5d6bb08c71a"
REPLICATION_PIN = "f0d88b8dc63d0f74e853ed42d5b45e0fc9ad74bf90c3a0807f7a0688156ad0c3"
DISPATCH_PIN = "624600662fe8eb57db74188d3212347497a3d56908afc9c3eec8e502c13ac000"
REFORMULATION_PIN = "cc0cff487461fd408ac9bb5904e13d8fb0e1d9800762582505d30805a1b9d76a"
ABLATION_PIN = "91f5a746014fd27e3288c03c2f942e6762aaa1d642ba2417c961ede12b746115"
SESSION_PIN = "535400a7dc6024f9ad4553dfec3c591d31e1c2f8440bdd48f1c6e6e9b4a35b5c"
GAP_PIN = "02e57b071311a116a2ee67d0d73659dcf9d510ec0983ef8664740b0ddfe6ca2c"
PATHS_PIN = "a6d78cd48aff26761df02f914a90cc9a3235c0e696919a2ece6f20d531e6da31"
MAP_PIN = "0ec1b908a0a13c5bc0f0075f1c7202091a2ed80d471e054fcde967d649f9ac0d"
SEPARATION_PIN = "c13213786183c93941ae62f2fcfab0069a14505f0d0439f68cc17ada834b08a5"
FIXED = "357aafea0ef978be1018db90b86544b0c54dbbfd67bda088fa649506e68c77e1"
DOCS = "8637c359ad46743e0a0da7148418774ce7a19bfc457ef2c113abd9b1ff5ea8c3"
PAIRS = {
    "checks/requirements.lock.json": (
        "672bb19c082b14878cec1084ea928611d0113e54447caa3cc083ce3b02500925",
        "f7ffede35249040567a70db5ef6332576b1904c579eb4944c0de92d8c946fc21",
    ),
    "tests/p7/unweighted.py": (
        "bd0b5f18e0bc4422ffb2cc555fc5c5da79f2c7b74088e2afb58006f32dac45a6",
        "21e2fe26955fee47d9a1324561d8c7767e2ddf200393499463d2563f8c1ea95b",
    ),
    "tests/p7/jobs.py": (
        "ca57b34557d50ea8b483bf8b62ea3ef1a3ed98266f0b14ecd2f3ee7b58ffe853",
        "edc87d20810ced9864b489fb20be1e4384eea382d08b67e14b8a3226c339be6f",
    ),
    "tests/p7/dispatch_search.py": (
        "6b6c0ba5029d1f361b977229f532f5de4cbe0d7b44f581dcf2df1cba293cfc81",
        "fa0102bd8ac57b97c1af8ed8f7cf90b11daa4e660b396eac736014b15ea34713",
    ),
    "tests/p7/jsp_replay.py": (
        "6789d00b0c96914d3bcacac57149eabe0096cea0aeba4356cf58e93657913b70",
        "965d6a6da2f8d5a33233b5410ef914a1d8ed34c988a90da4a455f196783c028e",
    ),
    "tests/p7/jsp_holdout.py": (
        "ffc965ca55a7ef47242d3951ad6bbbd6b698f16cc996dad0d641d607c312606c",
        "12c358a246dad61aa951a29a2948e9d10fbe0a24d6079860a11d4c173fa82706",
    ),
    "tests/p7/facility_pair.py": (
        "a439b062f5e1343c2a03dc3062fd563c056ffe65e8f8ae44cada4f52d2065781",
        "99ff30d17c3ac3ffbf7af33b0d0ed6e9754960e3f31d829b011b68aea1b5e35f",
    ),
    "tests/p7/facility_holdout.py": (
        "776ed98b48a6d9b0f02234691a0654201d6644d245386c4c7b3c88eb6839d160",
        "358e1bb35c338b94c890ce14561cc3f0acf11ec8ad9b29fad50f859e5adf1b1d",
    ),
}


DEVELOPMENT = {
  "tests/p7/jsp_replay.py": [
    "965d6a6da2f8d5a33233b5410ef914a1d8ed34c988a90da4a455f196783c028e",
    "6eae2fdfc86ea170533253446b968aeefb9c67857b00c292eb4144ce11993d19"
  ],
  "tests/p7/dispatch_search.py": [
    "fa0102bd8ac57b97c1af8ed8f7cf90b11daa4e660b396eac736014b15ea34713",
    "f14f9ccb3d972f3e438b3906f310334059db11bf1cc861a864066d68ea09978e"
  ],
  "tests/p7/jsp_holdout.py": [
    "12c358a246dad61aa951a29a2948e9d10fbe0a24d6079860a11d4c173fa82706",
    "a0725aaeb885d50dd94f4696e019c0681370fadecbdcb6390a94b24aa556df54"
  ],
  "tests/p7/jsp_audit.py": [
    "734f31b769de7b3ca2ea81dadebced278a8c2519bcf9a361181b74eff4f986cf",
    "00b51a5f04322d6dfae317da0e7b7a41c6bc1fa012a6e16fc072480d3d6b4055"
  ],
  "tests/test_p7_jsp_replay.py": [
    "d8c4fb6226f06d6bc27ee8ff661e1e87c72922b7728028f064a8e3421e3e944b",
    "f91b7d370afd20d771aa1e2bdc60364caa1618d28b3903da059db96ce749736b"
  ],
  ".gitignore": [
    "55bab47c89e3d766894bc7bfbdcf537f6e802cfffd0e9a2441e145fd5bdc8a65",
    "dbd6d57037ba846c90e3bb8279d4f082589f5a9b1f57d7e282f1b1be26d6d004"
  ],
  "examples/production/task.json": [
    "010fa9edd36c895b0268e35ae2a30e40e2d91118f3cc3f548f7e0bafe7af3ab4",
    "dfa090bd8c35056bf67dc9f6096aae5dd7df491c802747b1a2cafa7b3d287621"
  ],
  "tests/p7/unweighted.py": [
    "21e2fe26955fee47d9a1324561d8c7767e2ddf200393499463d2563f8c1ea95b",
    "354ccd6eed6f0ede99d69c5a87e9cedccd65275ff9eed1866beec322710b00d5"
  ],
  "tests/test_production.py": [
    "b06b88bce11b76df8af64496f342451de4273a09d2e53d3274573830886da789",
    "8b2a8ea4055b137d7b33f8bcac307931e5867a0bfe140d0dc462f2f4ef142c41"
  ]
}
ADDED = {
  "core/semantics.py": "b6de0871b8c7dd874a0ab4d4ba6dc0b1145ea068f2f91750e17934735ee65da4",
  "examples/semantics/expanded.json": "870bd33f676c307547da4825a2ee3649f3f5f05ab35eda7191a85eafaeda5440",
  "examples/semantics/knapsack.json": "bc7902a829bed5a8862b487da01d996950546ea8d12f649bccb7ce076e7dfc4c",
  "examples/semantics/production.json": "2689fa3cd09d98a7f33895dda7a4de6a9fd156394fe99281c2a5baeb3789bd27",
  "formal/ORProof/Semantics.lean": "7113e0282382df3e7022f105a73320630fa034042390bd136a765ba755fd12bc",
  "formal/semantics.py": "4e32ea5511d1257fb7725c9ba1373de11b7dd5bf4d69df11ed290f1d1508ef69",
  "frontends/semantics.py": "0735e1c1836cf1d67c7d5d86116f2b94f9fd203e65cadb31d25e5176b9da4135",
  "library/allocation/fixed.py": "c8dc1ea54a30c002b340818331d609a40d9eaee1c263f79f05aad10517cc6cfc",
  "tests/test_semantics.py": "c52abfcf1681b85956783c55a9e5f21fa8b5c3431d8a0fe7930798f3fdcd9ea0"
}


SEPARATION = {
  "core/synthesis/separation.py": "a9392da9c4d591f99e1a3431ce3d2dc3a03e2e954ef839ef66fb707edb918d1a",
  "formal/ORProof/Separation.lean": "82e489a8899964278a6ecf528e9ad72d7aa71304b9828f6c3296503d881f1bbe",
  "formal/separation.py": "1c572180dad0e70de591fa2cae897dcef117c121f7489561650afd318b3d0ded",
  "frontends/separation.py": "26149f7255711699e30c439892089eee4d50e589dea07f42a2b247a17487d100",
  "tests/test_separation.py": "5077aa7b6cd57dd35590e8b794c2d1218357185c64d740d5c1f4b86ae9cb1c55"
}


FIXED_MAP = {
  "core/transforms/fixed.py": "f6999694cafda8dbb33b953571490f87b0baba62d5fdec5ade7fb3bd71f75c49",
  "examples/semantics/complement.json": "17d2b90dd6fad678bd71d7bffe12b21bc597cc7a46992f38d641823d8afcc131",
  "examples/semantics/relax.json": "1815e660cf05c7d0af200af261d3259234f58f47feac7bad7c90202229f75bf2",
  "formal/ORProof/FixedMap.lean": "d0b23ab0888dd3f179782bc3866a4276b85366637baa0e92ac584601f62db626",
  "formal/fixed_map.py": "64b5f9d4ad1af366092744c0fa270aae5b2674194ade69f24ebc770b7c42fcf8",
  "frontends/fixed_map.py": "58d898ca211f9fbf0512aae372c7f0fbc52b82fd3130648f25fbdd274b128745",
  "tests/test_fixed_map.py": "aaab1373cbdf24dc3c2624533919e857e2303e7b0ca22aad087bd2165f6a8f22"
}


STUDY_REPLAY = {
  "library/allocation/study.py": [
    "89623775fd2b5fe9171dd659dbaf77f895e40687e50e871e3e8e05c6c822df72",
    "ad5f448871971b41e10ba9d0cf3a7530cd8dbef5d4d84f507b008440e5a9c9e5"
  ],
  "tests/test_portfolio.py": [
    "5556e69daf5f95dc038496a5f6933ea971096400b027432a3a307d30a816cf26",
    "aa807b2909538163e3e6a556d0119c1ee5a0ff87bccc513e1e1b50bd2eaaa84b"
  ]
}


PATHS = {
  "core/program/draft.py": "a0b59a70b48f6eb7fa2070bf8f1edba54fd7b6f663b4115c916c851e8f6d4228",
  "examples/program/obligations/base.orp": "a99c3e49a179222f71e0d7a3b861f0b91c71c8f1305e873e95c9773a88a95870",
  "examples/program/obligations/guard.orp": "03b59ef8ce032d465626a28983624b394991ae5a59e61793bb1350366844a435",
  "examples/program/obligations/inputs.json": "b6280c849f943d9ddbccaf3942bd4e31f9e74a7f2d544e3134f0bfce68e690e5",
  "examples/program/obligations/missing.orp": "072b9883bb771b7035c4943e502c705eb5d8a9f858468b670b351704f0fe1021",
  "examples/program/obligations/prefer_two.orp": "882a84753be0bf31235b1027f1faad95f20c280a5889c320a17d235152edf60a",
  "examples/program/obligations/unfilled.orp": "dca443980d93a92e6ff25cc94214c25bdb415bd796e07467120e5ec039a07b7c",
  "formal/ORProof/Paths.lean": "c561bc52565916ed722f20e5b68b16d5c06e1c21cc46aebcc31dc9890f294f2c",
  "formal/obligations.py": "4e77d658c1ad74a8372a663580f1e4866943729a296688b4d12084644cae4b24",
  "formal/path_goals.py": "169e47a5442694ef19502bfda85de77b0bcd887881199c185ce392ba8b0ae462",
  "frontends/obligations.py": "3514ad5a942c3908d2d21741acb2629bd9f4d111e2e5b3eef69fc5ec8c76a63c",
  "tests/test_obligations.py": "4680ccf6e351ebbbe599840e66f0c1b2d85102c370bc175789681161263d3455"
}


PARSER = {
  "frontends/program_text.py": [
    "87e506e45fb3eaa8b50e26f2df844ad58dd3a8277d2a8de2042970f70e008353",
    "c97ec6f974fa245ca86840f78b5c134b6926f2057f50d2a37be14e478a5f81ef"
  ]
}


RATIO_SEARCH = {
  "core/synthesis/gap.py": "5979aa94928f258dbecd7deb551912098e4359229131cc0a69b21cfa73416dda",
  "examples/gap/capacity.json": "c5c8ce5a588873855c9036b0ee3cd37870d87d23e0fbd1a8170e1b6d322cd4b6",
  "examples/gap/cover.json": "310daebab9982841ae05ad18b74c9fb2cb1a2a082c1775e208ad824c212fc75c",
  "formal/ORProof/Gap.lean": "daf6293e2f8bed01bee7b4f49e9189a8594fb8f6a2b002f0da0f6a23f44c779f",
  "formal/gap.py": "3c96b6e2ff04fd5cfc5aada547ed46088ee00c2a7207d41a5b207d6917b4c541",
  "frontends/gap.py": "1b962e01809252135c52133e9d2fbc67a82ac0c34a26c32829fd5fe3b6f96949",
  "tests/test_gap.py": "53580ba141bfcc4112568038896b908960886041526eb272bf4ffe9771ac6b79"
}


SESSION = {
  "core/synthesis/progress.py": "6a16d6fb881b27d76be0a9855308846d0cab028eaf877474006583ae1022f6f8",
  "core/verified_journal.py": "a721fffbc933039785353f94531ddc6cf4df4f8527dcf297235b043b4cfe7d78",
  "examples/agent/gap.py": "530d4e89749c6b50bd25768cc0fdee1c85665f27efef17e21d1755f646f2f250",
  "frontends/gap_session.py": "ada84b30aecfe5f4f26137cade8da8472e2ec1d3ff06904256d535472b5fbad3",
  "tests/test_gap_session.py": "89d2c01c895060c56ba2a3896d9eaa7b5ee773aaa6ea55eebc4c12d5a837dc29"
}


SESSION_EDITS = {
  "core/synthesis/gap.py": [
    "5979aa94928f258dbecd7deb551912098e4359229131cc0a69b21cfa73416dda",
    "c033d647961b8eb96a345b7b0421d1f3dbd067f7316e04905cb10a0a8d0f5fd9"
  ],
  "formal/gap.py": [
    "3c96b6e2ff04fd5cfc5aada547ed46088ee00c2a7207d41a5b207d6917b4c541",
    "3f8e556ee0be9eded6fd34061fc6453f1f2669bd2007d31664c8218fbf351181"
  ],
  "frontends/agent.py": [
    "be76bfb5f9128238c3081836014170be4b97f4685ce3a847bbc1fcd148944464",
    "8d9fb1caef4fbd59b79b0851b4e510fc271ba7cd664b8ea2bed082c131247676"
  ]
}


ABLATION = {
  "core/synthesis/ablation.py": "265bb4686e332118ddb39dcf1611c62235cd81c449925e1d14e1bdada5007b97",
  "formal/gap_trial.py": "a3eea7c974fd6a754b67d757b6a9757f2f5030af63a91b9e2b928e7e0b2e636e",
  "frontends/gap_ablation.py": "7a7277ca2a07dd8b9dda64c42abbf3ac2a6e444a061a940f1725efa93b56d484",
  "library/gap_methods.json": "0a8fe390e330bd3b81cff10de745aa4db59f3fa7919f62334f51532e679aab20",
  "tests/test_gap_ablation.py": "c1ef52620af60f3ff32150eb0470ca3526e993b90aa4def3a16353ad7b939882"
}


ABLATION_EDITS = {
  "core/synthesis/gap.py": [
    "c033d647961b8eb96a345b7b0421d1f3dbd067f7316e04905cb10a0a8d0f5fd9",
    "93b224473bd42f8efe3c392824bf9bf6fc75bf606d0ebd888e65c0da50814ac4"
  ],
  "formal/gap.py": [
    "3f8e556ee0be9eded6fd34061fc6453f1f2669bd2007d31664c8218fbf351181",
    "e57c096dc62261c054f2573dbfa93325ade4548288898d6c29494f5061778e78"
  ]
}


REFORMULATION = {
  "core/synthesis/reformulation.py": "3eb429b3a7e3d2294fa5ea52749bf74c000505edcc63483a6a0a718bc6828027",
  "formal/ORProof/Reformulation.lean": "1435c1c59f0b7e497cb1a02b9835f6a4791e052b703bf3a30150a3ad9d53f1ad",
  "tests/test_gap_reformulation.py": "c29ae40e4b4fcc43795f52112894951fc995c847ed3ac043557e3f7f4ece7a0f"
}


REFORMULATION_EDITS = {
  "core/synthesis/ablation.py": [
    "265bb4686e332118ddb39dcf1611c62235cd81c449925e1d14e1bdada5007b97",
    "dcac565342c681a0914d19913ecff4c02705ae206af46d4ddd026eccd21d4693"
  ],
  "core/synthesis/gap.py": [
    "93b224473bd42f8efe3c392824bf9bf6fc75bf606d0ebd888e65c0da50814ac4",
    "bc729d7a920ce3355322bbef67f6fe3ec2dbf516b5747c138fddf9c2ed7cbb70"
  ],
  "core/transforms/fixed.py": [
    "f6999694cafda8dbb33b953571490f87b0baba62d5fdec5ade7fb3bd71f75c49",
    "a34eb3b806906e5ae1be3a30f7fb36e0d5713eeea8bacb0cd904bb65afbd2c72"
  ],
  "formal/gap.py": [
    "e57c096dc62261c054f2573dbfa93325ade4548288898d6c29494f5061778e78",
    "56b9ec47cadb8a42c29fbeea2ef24eae54483a33b23422681f1f441fed0d5615"
  ],
  "formal/gap_trial.py": [
    "a3eea7c974fd6a754b67d757b6a9757f2f5030af63a91b9e2b928e7e0b2e636e",
    "e684c7eb2deaf66354059b4829ceb45c90b15f1bcef0a7a99a08fb6ed95863af"
  ],
  "frontends/gap_ablation.py": [
    "7a7277ca2a07dd8b9dda64c42abbf3ac2a6e444a061a940f1725efa93b56d484",
    "786195a5ea7ad60b3d0e54f2a3e452deb2869eb0e1006a4bee51a63d3ddd5a71"
  ]
}


DISPATCH = {
  "core/decision.py": "af70443270739260f82845394e8a6a418156928a9a77089fa327b650c29d22e8",
  "examples/production/events.json": "0ee9a7bc98090ffde058f8297fe2e2f213d0d81ecf1397f7757fe299cabbcd84",
  "formal/ORProof/Dispatch.lean": "230ef64a4d908c4a41ea21b358a3775b2deb23854c2a00471b2ed4884e1807bc",
  "formal/dispatch.py": "a962049c4f78331e4e62a7bf4487e6b77257236bd2dafee64e0bfbf5ea916eb8",
  "frontends/dispatch.py": "e398fec8fd5eba5f444419b685b66efe9581f72c16172d3468488f2eb3bbcde9",
  "library/allocation/dispatch.py": "8b832e575d5ab75a35bc1fa831a68b3cdd55623c3dc896ce4079b6dcb0f780f4",
  "tests/test_dispatch.py": "1b4ecca5c24b126bf29fab9aeab3cd3bab77f79fc097cd10931178fefe1f6d61"
}


DISPATCH_EDITS = {
  "library/allocation/model.py": [
    "730d614a4945064d7fc556d3f86c336c5a33947fd1bacd3f9b9910fd0d5f267e",
    "98398ea80e24ee386c1477946d5d1fb5117de07ab021cc89b4316a64a649b49d"
  ]
}


REPLICATION = {
  "examples/portfolio/repeated-results.json": "7cc85f879494d955b96732fbcf0615cb5fff0ead851d91a16009e15bf3481de0",
  "examples/portfolio/repeated.json": "4fd71f83c017f7c5e182bd71a6cc17416c3a45a77205bb7e45e2cc733fdc6e57",
  "library/allocation/replication.py": "e93b618edea1cc4dc2dad7f8481c271b80645bdba8fcd37bfdf96923d26820d2",
  "tests/test_replication.py": "5a17eccbc3a4d54a0ef8d06a3fc94215583664b6f4f83f156a6873eaca60c858"
}


REPLICATION_EDITS = {
  "frontends/cooperate.py": [
    "562e164dcc280a716d22a213bd6a2ec95397dafbd02d21cf6febcef732df3843",
    "4d2435d2224dfa672a798cf4f358d2029322701ea00ce1fd17506f6081cb169c"
  ],
  "library/allocation/portfolio.py": [
    "1a1e4931c2f8ce7dbedc49ab98b5fae7680ef4e25c7075d40fba4926e1e90e8b",
    "5aeb61ae341f3feb2bd03a1b996fbd0dc9cffab93beda638088597a8177e5564"
  ],
  "library/allocation/trial.py": [
    "a738e2c3612869d2be10740db41a67791765d1cf59dae07657f6f98221e53fbc",
    "6f4bde8810c4754e41e61893444c4df70487de3b8f9dec749652ed1f4160ea27"
  ]
}


MPS_INPUT = {
  "core/mps.py": "7d42d56e28bf059529ccf9f561e88512c23f1c93cf1141bf9b61a6563e6e9292",
  "examples/miplib/p0033.json": "2fcb2e8f8b148e66a3eabeb3eb9a7b4d5897c2169e74012280c24aef18450f52",
  "formal/ORProof/Mps.lean": "a8b3d5f35f5cae05a2f306f4c69a70fce3945febaba2af83c5c6d00849d632b4",
  "formal/mps.py": "6e12e004db26c4684e11b532c5c6163bccd55cfc0bdb64e34c790dd75bf7714d",
  "frontends/mps.py": "45f85ebf834b0fb022a92b7114cc2546e80a30d557d9049cf42af9747558f3f6",
  "tests/test_mps.py": "ac40ac7d46892f77cbc1a6da2d09edac7de0f05a0ce39f0f05ed94443b969edd"
}


MPS_INPUT_EDITS = {
  "core/semantics.py": [
    "b6de0871b8c7dd874a0ab4d4ba6dc0b1145ea068f2f91750e17934735ee65da4",
    "df82217195b368803a4a382f0782cb4ff931e6ae7fb466877878fb630204145e"
  ]
}


SYMBOLIC_MAP = {
  "core/transforms/symbolic.py": "da394663bc23caa4101632b2b15f9e0283785b8c1c86db46a263de36f89d794b",
  "examples/miplib/p0033-map.json": "e7d2fdd9e1f853f66a1ca0aa2d7d4d0964cca2bda9c07004e2d9a1f3c382e1d9",
  "formal/ORProof/SymbolicMap.lean": "59dd6d9876efaeaee6e507a47eef4244a4971898b7b05a8023837067bc87555a",
  "formal/symbolic_map.py": "30bbc54dcdd348a533401fd4629b50780f606604b56ceddf74aa10d9d9e09189",
  "frontends/symbolic_map.py": "00e1ed1eeeefe8b6aaab4a39eb1843ac8686238078d3ff61b4246918ded6bd79",
  "tests/test_symbolic_map.py": "6c67b16301c4650f2a598e9fddbf437e8f57b5d7345f469c792c0ffc9df5e059"
}


SYMBOLIC_MAP_EDITS = {
  "core/transforms/fixed.py": [
    "a34eb3b806906e5ae1be3a30f7fb36e0d5713eeea8bacb0cd904bb65afbd2c72",
    "7cc3506b86b043a9b0b4ed8644b11311cd541fdbba05988dbcfbfb21ec3d5827"
  ]
}


BRANCH_BOUND = {
  "core/synthesis/branch_bound.py": "a884df172de529a6923f1d469dd573e7df7ac9b0cc7ad6acde34ab25d53810f5",
  "examples/miplib/p0033-branch.json": "840b531cba26fcc513e164981f584c8ffa7c8bdcb2b32e36d6cf5bf0691788bc",
  "examples/miplib/p0033-tree.json": "2db30ced9febdcfdcb815b1c9d0c1048f56762ec71e647bc686be5a68b9c3ade",
  "formal/ORProof/BranchBound.lean": "e8d574b8ece6170cabea1e1a97a3dc53bbfd98caa94f9220b3adb3a548bfa78d",
  "formal/branch_bound.py": "b16132fc7fd164743958b400c696fbf1e37f5f3b1068dc36396cb27c519da9e7",
  "frontends/branch_bound.py": "cd1306f7e60ad3f5089165b293c1af1a856aec9b5debc9c18f55cd9de0da9ba6",
  "tests/test_branch_bound.py": "182d6af00913b75f10a62d22fc9d7e4c9bfbc6518489f04d93145a1d396d9801"
}


BRANCH_REVIEW = {
  "examples/miplib/p0033-review.jsonl": "055a9d029c3c2c4c5b29e8867e498f05a71d4a937d5eba3656ed76a8b4cd4a2b",
  "formal/branch_cache.py": "e10fa778833026f2dfa68f35b9d30943d6b8885f6174f2cc6cfffbff56a738d5",
  "frontends/branch_review.py": "7f2acfb2bf834d2b35d978c273b2bb648b42ebbd3441e9c8498221b0b0834b6d",
  "tests/test_branch_review.py": "818daefe63478381af9acc91c9a54f59f7caf848128eb130524eec75a3fb1f5b"
}


BRANCH_REVIEW_EDITS = {
  "core/synthesis/branch_bound.py": [
    "a884df172de529a6923f1d469dd573e7df7ac9b0cc7ad6acde34ab25d53810f5",
    "bed4688d1224f74d9a90955e62ddf2cba13e5542b85015b339e89d28ec0acb1f"
  ],
  "formal/branch_bound.py": [
    "b16132fc7fd164743958b400c696fbf1e37f5f3b1068dc36396cb27c519da9e7",
    "65cf9ab3d4ec8a01452b0accff0d0cc5fdce861360c948ba44d1a69d39a4e5d7"
  ],
  "formal/kernel.py": [
    "8e20208c9e779b2a6672eb25efa6f47b4e9bf8e58bfcd4e194533340a70bc5f9",
    "8fd4f5c3b062e011bd3b95ee22af583e6b900652cf18704664d552474e4313f7"
  ],
  "formal/symbolic_map.py": [
    "30bbc54dcdd348a533401fd4629b50780f606604b56ceddf74aa10d9d9e09189",
    "cbdbdac7c89cdd2cde148a2139de0c734ac2ac89f281fd79c9ea7ce6a8a699c6"
  ],
  "frontends/branch_bound.py": [
    "cd1306f7e60ad3f5089165b293c1af1a856aec9b5debc9c18f55cd9de0da9ba6",
    "74f11803e7f6ec770937f47caa8512a5b7f68d5b22f6f975fe31c480842ef880"
  ]
}


BRANCH_AGENT = {
  "core/synthesis/branch_policy.py": "35adfa38ffed48b2fec48c1f8835dd5c99e600d7e0718a4817a37b9bfb50530c",
  "examples/agent/branch.py": "0bb8fa0046e5210d5332d9ed8e6ca51d313ed5619494b1df570bbbe7e34ce4f8",
  "examples/miplib/p0033-policy.json": "6c752bb1df048c55afcf949f14b85deecb75fc7184ec4bef8ad70c8859ce6df5",
  "frontends/branch_agent.py": "ba3220d9b147d1ce7488fa08dd0724bf122134af67e9a7cec8905a24e156a104",
  "tests/test_branch_agent.py": "2f3951c9ebcfabd7ba1e718152f997285d66a81fceac462767bdf8a6f457508a"
}


BRANCH_TRIAL = {
  "core/synthesis/branch_search.py": "18ff610b30a1e70c3ce1b8ea9803d424dfb4c43db504860be651980ffeab0588",
  "examples/agent/fork-proposal.json": "663acf29debc8aee96b963f5bdce4798cadd8304e718d4687865ea8d78ff581e",
  "examples/agent/fork-trial.json": "2850d55ff5398065a65626408743c240005b31913226a0683508495e568b234a",
  "examples/agent/fork.mps": "f49d1c47d7cfc5692a1d0a30bff3ae9d502b86e56d32f69939876836c835af02",
  "examples/agent/p0033-trial.json": "a624c81c224f51c27d49916426f3f76508fc08b8628a8095149299f4f4c937a2",
  "frontends/branch_trial.py": "a11a09fa1a49124e22884d27766bb03ac2fa5436a7ae637571bc07605c45b52e",
  "tests/test_branch_trial.py": "412a12621f1639d6b875fdfb794749524429581443d9ea885dda2963a1f119a9"
}


BRANCH_TRIAL_EDITS = {
  "core/backends/discrete.py": [
    "4ad82ad6e4c693040ed777d4ecec31e4789d140afeff519d23f9fcfd7b221504",
    "e577ed16f51fae4218b47b4243d4791a6f138e188071fd49e73c184ae5dbe54a"
  ]
}


FACE_TRIAL = {
  "core/synthesis/face.py": "5263d5a40c7e528848fa2df6cc4b78e468531de57055e5b7286cb4d08a925e7a",
  "formal/ORProof/Face.lean": "635e0c3dcf742768359a50ad171d8ced23aad05b50e4d2bc1d2b7b9dd868614b",
  "formal/face.py": "963b52f034ff0727536037aef890ab0e73c496ad4eeea75c4ba9e7cfb80083d0",
  "frontends/face_trial.py": "23f463935a3474c41b0f815b07f8a278b4d68cc43f92a8e89063c6818c8a4f9b",
  "tests/test_face.py": "9f6ee4c58e5d973ff59b3320c0fd679d7d4999680cfda56c0aa140175c56b76e"
}


FACE_LINK = {
  "formal/ORProof/FaceLink.lean": "700f2357c114133e1b32f7aa0abd147b9f9237496ae7809a3b9bb5b681bb59c1",
  "formal/face_link.py": "d7e96c4e136874c583183129d7cdbf2bd7fa06ea2a3eaae4e36355d796835652",
  "frontends/face_link.py": "f4b6cc1e9bb42fd11af6c26789c247c0b48727636da6f1341cefddae3931bf56",
  "tests/test_face_link.py": "12317a5ccb7d16efa88888168211063b1c4fc28f8b65f7e71fec867afe150f37"
}


BRANCH_METHODS = {
  "core/method_runs.py": "e570495896155d1f277f583f3abda6d62345ed122e9c3f434706aff4bb3aeedc",
  "core/synthesis/branch_methods.py": "79f278ad8eb7927860cffe67e3fb9111ab1416dffe6d03da1ed11941b5ddc838",
  "frontends/branch_methods.py": "e91a2b7a3a44668aeb01e038c36d705eea22216e17dc49959055039e654c8f3a",
  "library/branch_methods.json": "55699762e09b304247b6b064a1cbd28e580ce033b0b8a90483c478b9f21de3bb",
  "tests/test_branch_methods.py": "d7a14d93f358d7ef633df0e0b0b24989c588972fa5b549f8553df810f749afd5"
}


STRICT_BOUND = {
  "core/synthesis/strict_bound.py": "db09cb07a09f44ffad19a2e1715b28c6ca279c4774b57eefbfe94135a5d0d5ef",
  "formal/ORProof/StrictBound.lean": "73e16de7248d54b19f5ec08683e8647c821a4b60fa75fd8a23521486e78702bb",
  "formal/strict_bound.py": "2414514640ae2077c8b8083b25e9762b719028f2aa34e6decc0530db658deeb7",
  "frontends/strict_bound.py": "1e28ea370dcd63e588a36d7367021f370b36c696f19e10ce04080e3c1f6709c9",
  "tests/test_strict_bound.py": "60460a665ab65648be197b5b45b016bf06b3e24f11d8875cf89d00fd97f32072"
}


TASK_REVISIONS = {
  "core/revision.py": "de75b0ca7ca57af67b27de9e2c65b4d80c85e35f50db901a6c54c75f3731e07e",
  "core/transforms/permutation.py": "38468a2b3928451e45c302c28d612929ada2ac5d279d69fce086072b72c0955d",
  "examples/tasks/columns.json": "f64d63f7474d5f6f49e1eaac632ea7412ef34be4d119756faae934ce1bbbe09b",
  "examples/tasks/longest.json": "8f6d3626ed23b9ea3df176ab58535437e6310fc4719c0bb74e5753234afc7084",
  "examples/tasks/pack-changes.json": "7ea8b1600e989638f7565a86fccf6bab82746f277b23c36b571b79d5e035b250",
  "examples/tasks/pack-swapped.json": "bb4fac1716dd83b04aefaf7b5b62762d71e9e99db3c4a80b9a46e30f85121650",
  "examples/tasks/pack.json": "5ee5b834d1a167705be5c1bb0cf4ee2c37f0b50d78250235230061aa4056935c",
  "examples/tasks/schedule-changes.json": "e28f6203853477dcfd9b410e36e8dc452e7aa96382a3ac003dd348ad20b5b19d",
  "examples/tasks/schedule-longest.json": "d4167c631854bde5b4f86b349a08fa12905f9991210125443894e1800dede5a5",
  "examples/tasks/schedule.json": "43dfb5e6118aba335a34b4e7b804412a24808badae0fb4e2e05f1c62654c9319",
  "examples/tasks/swapped.json": "fcac1bec3d6b71492c27340996708d400996dc1f02b8ebcfc2816bc56a605848",
  "examples/tasks/three.json": "240c1cd19f82f3a93c364c267d13cc30077b260c1965ca1a896e0d7a09552006",
  "formal/revision.py": "8f0dcc02d3c197ccd6eeb8b36a521048ee477112eee4b5ba64b9d14c8e748289",
  "frontends/task.py": "85b8323c8d7e99c900504279864488e6ba069ff9c890b12141266ef56633f382",
  "library/instance_lemmas.json": "69fa285904fdace933b13071c31c599f51ebc17835f6998420e0150e396b652e",
  "tests/test_revision.py": "4b238ac07af54f3c5b9cf463d85d81ec5d4bde22031e944dda3367858aa33839"
}


SCOPE_SOURCES = {
  "core/analysis/scopes.py": "2d1d62ead1200785071163ad811c01c9f18e8fa1969be4c3dc0f7fca29564695",
  "core/fixed_binding.py": "72645133b628e5faf73f2d08bb79c92aad7c0a0688940a10216e048873194557",
  "examples/scopes/expected-candidate.json": "413ccb2c637c478722fb4d7502bc6db4a6cea8a1eb7d228ca99739f5ff0b00a1",
  "examples/scopes/expected.json": "b5703edee0f704f04ace5146849d823063a8c063e9936a03d4dc1d0fe897fbd9",
  "examples/scopes/facility-candidate.json": "835c8aef0f7c38fe95fd1e3a559ca08550dc6e210ea24263f2e4ddea3f8fb177",
  "examples/scopes/facility.json": "4ada9464e111463ad7db7b6abc1f86662378d771d8f5686732a8c7a5ab7e505a",
  "examples/scopes/inventory-candidate.json": "413ccb2c637c478722fb4d7502bc6db4a6cea8a1eb7d228ca99739f5ff0b00a1",
  "examples/scopes/inventory.json": "6af223a6f6597b12b800b832e09ba790b27046e93f7a82910ec199edd0f7df56",
  "examples/scopes/online-candidate.json": "0304521fa1cf38affc169eb2a7102b84625a6f8a39adaf2d2d1a097224894b0c",
  "examples/scopes/online.json": "4f34a565b26ea253e68574831049bd4997948a24cec04353022befb44cbe49f5",
  "examples/scopes/quadratic-candidate.json": "82c8fa85e5d6bc6fbc200ae032f48e77af795e18225c9ff7908e2171c3a772ad",
  "examples/scopes/quadratic.json": "cd8eaf878c6f37d48e5ac4bff8ac81bd39c9bc09613cf9bc18d45739e014f74e",
  "examples/scopes/quartic-candidate.json": "159724a8bb7145e9393c4cfc29153996c0ebba8acefb3d9a9a512c806d91bdd0",
  "examples/scopes/quartic.json": "338b3be55610056d995d74fe90f8116a1cdd22d6ea96bffc5e0056b6b0f5133a",
  "examples/scopes/single-item-candidate.json": "261bab047a1b5c28401efe8c3f6d3e2728dbcd744fffd79696411763140a6d4b",
  "examples/scopes/single-item.json": "e35ce3dee1e1763df73ae86e7c167999d33308a6791dc937664c8b1e89a1ad5a",
  "examples/tasks/box-analysis.json": "d187cb50236b05cf2cb63bcb34110b8463a0e2cfa19d75d2ed18d773df20d872",
  "examples/tasks/periods-ab-model.json": "606f3a0ba0783aae9452cd2f2313323d3366a68000f53e09687455a5e21c1063",
  "examples/tasks/periods-ab.json": "12bac613034c69baf2b8536f455935a89ff749dacd10619c0cf02df181812700",
  "examples/tasks/periods-bc-model.json": "3f44c16f725581d123d82caa340a5f522a5210b49e4c5b81d4b777c011239233",
  "examples/tasks/periods-bc.json": "ea82ef54663955e8ca393b7cbe248c21e3f1dd66cec1cc651ae6c9f4a299c0e8",
  "formal/fixed_binding.py": "64ef2daab1a6fed965dbc5c8d3ac869c8dc180017a58a231456ec21b0c483550",
  "library/allocation/projection.py": "cb5363532065511de1e1fa83a202e79dbb6af92b9209e03d7dea0b3c33aab5f5",
  "tests/test_fixed_binding.py": "2f0b1eeb8ffcd4e3f92de478d113a4305ed92af9e009e7e3ce4f4171b7b09be9",
  "tests/test_scopes.py": "71292e1e38bf956eb1283d8f62250489764d84023685f613944bb77d6c31532a"
}
SCOPE_EDITS = {
    "core/revision.py": [
        "de75b0ca7ca57af67b27de9e2c65b4d80c85e35f50db901a6c54c75f3731e07e",
        "4dccde3470e4f319e56c53a3d3951d4694ada58ac5ce54cf60e13f1d3271573a"
    ],
    "frontends/task.py": [
        "85b8323c8d7e99c900504279864488e6ba069ff9c890b12141266ef56633f382",
        "143c4494af947cbcac7788eba6140b7009b066a05876d31f922bbc240ac4a9e3"
    ]
}


INPUT_SOURCES = {
  "formal/ORProof/Delivery.lean": "9970b2a01c3b3b12a6f4629bc56c8160f820b9f4860f26eb3b50c5f0efb25da2",
  "formal/ORProof/VectorTask.lean": "fa9430366edc482f76cf1c43617b2d26bd06fd679845ebde9fef72177a08aa09",
  "formal/delivery.py": "34194b33c1f5718780ad85f2d8af8d516f5a175b297bd4f0c49d9c3b842af1a7",
  "formal/vector_task.py": "5af6f1790f46221c6d60a54eb94ce0e1188cdbf32a2340c1cb6f65ab87963db1"
}
INPUT_EDITS = {
    "core/fixed_binding.py": [
        "72645133b628e5faf73f2d08bb79c92aad7c0a0688940a10216e048873194557",
        "c972cc60ea18e2932fc0ee0c74f4321202840850de25c8ed83f2196a8f7ffe59"
    ],
    "core/revision.py": [
        "4dccde3470e4f319e56c53a3d3951d4694ada58ac5ce54cf60e13f1d3271573a",
        "cb8c538f67ca0040d75b46a7ecd989490c25d733e368a493d0a284d9ebade670"
    ],
    "formal/fixed_binding.py": [
        "64ef2daab1a6fed965dbc5c8d3ac869c8dc180017a58a231456ec21b0c483550",
        "1b7ead73e4bdde1c9fc6b620ab042e62009bfabd34de2ab12a5e38add79428b2"
    ],
    "formal/revision.py": [
        "8f0dcc02d3c197ccd6eeb8b36a521048ee477112eee4b5ba64b9d14c8e748289",
        "7029765c128bdf6a0bf9fd531f946d9f79d8b87b6f0d306d654800c0e689b8ac"
    ],
    "frontends/task.py": [
        "143c4494af947cbcac7788eba6140b7009b066a05876d31f922bbc240ac4a9e3",
        "9c4d0d3befea875012d28c9eaf8056fa5180a947066463babc93548c387d9618"
    ],
    "library/allocation/projection.py": [
        "cb5363532065511de1e1fa83a202e79dbb6af92b9209e03d7dea0b3c33aab5f5",
        "cff0a8c8a46c57f351bb305f36a855d87b65d4294aca5c05577fd95caa2f6029"
    ],
    "tests/test_fixed_binding.py": [
        "2f0b1eeb8ffcd4e3f92de478d113a4305ed92af9e009e7e3ce4f4171b7b09be9",
        "aa7c27d72ff32f178ddb0dd63f28e388cb04e01ab810c589d01f94c61474e6ec"
    ],
    "tests/test_revision.py": [
        "4b238ac07af54f3c5b9cf463d85d81ec5d4bde22031e944dda3367858aa33839",
        "86262f3708f609141a51e1caa611d5f2ab7c624f7398004d5c10bde80ac87c9c"
    ]
}


LOCAL_SOURCES = {
  "core/dependencies.py": "2e66ee430d931bf2885768166f0f1a3d9b02b5f12c4774ef07dc79cd1205ccfb",
  "formal/local_goals.py": "817b0448bc5da38e6ab8b2cfdb68cca80d11b50556af77f0dabca3f209481b70",
  "formal/local_proofs.py": "d5fd948f8a2b0e0bd948e3d2c5c8141aeb877bf746985efa9629f0ce92539e43",
  "tests/test_local_proofs.py": "ab443adf608ac6de78de5b372d5394292c3227cf6e4d0617fe6aad942c4f5f14"
}
LOCAL_EDITS = {
    "core/revision.py": [
        "cb8c538f67ca0040d75b46a7ecd989490c25d733e368a493d0a284d9ebade670",
        "a200a1ca557defca7dd38fd1141faf59abeaad4de751479a5c3cdd1d9e57b0fe"
    ],
    "formal/revision.py": [
        "7029765c128bdf6a0bf9fd531f946d9f79d8b87b6f0d306d654800c0e689b8ac",
        "6438970cd895d5c3ff8e0af9d316b3c66435a868fe275749d832da1d4a10136f"
    ],
    "frontends/task.py": [
        "9c4d0d3befea875012d28c9eaf8056fa5180a947066463babc93548c387d9618",
        "c6b4176f5b6143d7a9308f87e53acc9207cc0192843b06c13ff2623d1b4d33fc"
    ],
    "tests/test_revision.py": [
        "86262f3708f609141a51e1caa611d5f2ab7c624f7398004d5c10bde80ac87c9c",
        "a53bd13a79e5bc458c1f8f982fd15c614d89abc7d096ceb300a552390614ab17"
    ]
}


GUARD_SOURCES = {
  "core/admission.py": "9f76f8b7b454a04e67bfe048f0c5afeb6c32bc51cd7ba04143d9f3db420526b0",
  "core/isolation.py": "f253650061b5435dce33d10c3aeac3e0a59a5859f5661c5ac40092cab7bd132f",
  "examples/guarded/policy.json": "e7804bcadc1f26f23086a2fc5c654d0256571b4a870157333e89f4008bec650f",
  "formal/isolated.py": "24e6b57767e6b81f1a0b06d9b8e2e989f7dc49503cfa3d4b9d56ceb3f3c12a4c",
  "frontends/guard_worker.py": "53434d7da3876641ff70d37f6da8ef212766db5618a64390b6d61cf695d091de",
  "frontends/guarded.py": "8cc42630fef579065cd1298a357016ed3f4594354eb2b099c4d3125d52b173b6",
  "tests/guarded_linux.py": "f86bdf729c8a2092f6b198c8a770e89be58dad83dfdf58d82a4095fd554ad0e8",
  "tests/test_guarded.py": "b8b6affc49059d213cb8825dbeeb51c43d40c8ffeb50adb994f588c42d039568"
}
GUARD_EDITS = {
    "formal/kernel.py": [
        "8fd4f5c3b062e011bd3b95ee22af583e6b900652cf18704664d552474e4313f7",
        "069bbaa5df7608fd91cb0671f8c89df125aca7550bf9452db0d92cc30ca31dc2"
    ],
    "frontends/task.py": [
        "c6b4176f5b6143d7a9308f87e53acc9207cc0192843b06c13ff2623d1b4d33fc",
        "e8b776b09e51986cf62ac8a59d0ca87d367d1cee8f057b804131d5b02c45cf2d"
    ]
}


DIMENSIONS_SOURCES = {
  "checks/m1.json": "e27eeeb63480e166677bee665b1cd0d3300874d9da7421f94ace87687383c76f",
  "checks/m1.py": "63950abd29abf51e756141a52cfe13bbf400be33243543c592c302dbc1121214",
  "core/dimensions.py": "a00f09de29c7961a7ec8f997fd2dfd38099f9edb896e2a8a83a28accd7c6b8e4",
  "tests/test_dimensions.py": "85171de43f8ef7c94122034593d052d2b4c0a2b262cd37bae6c5b5ded5a506f7",
  "tests/test_m1.py": "7fc337284cf9eaf5a5d68a46542726c02ba977e86967fb53c4ec1205249e9d0b"
}
DIMENSIONS_EDITS = {
    "core/revision.py": [
        "a200a1ca557defca7dd38fd1141faf59abeaad4de751479a5c3cdd1d9e57b0fe",
        "9fe635c46b49c3553df3c2e8bcecdcbfb65ebcf3f50139662bcb9c540637af7f"
    ],
    "formal/ORProof/VectorTask.lean": [
        "fa9430366edc482f76cf1c43617b2d26bd06fd679845ebde9fef72177a08aa09",
        "19ac6b031b65a2406421dcecfd4e06cbc0c85b53ae47e59d5b1715695bcf5edc"
    ],
    "formal/vector_task.py": [
        "5af6f1790f46221c6d60a54eb94ce0e1188cdbf32a2340c1cb6f65ab87963db1",
        "5084dc5e7464d6d95f7c68bdfaf7a90cfdf242677d2106dd2e114f3038e39e81"
    ]
}


REGRESSION_SOURCES = {
  "legacy/f0/5d2ff44/broken.json": "85036e9b3d3486a9d663dd435eafc009242eeacb4f39297393d8be6a32a98b54",
  "legacy/f0/5d2ff44/prefix.json": "17f78a7c253351d40073ded8c29959b6271908b65a1f18b9515eadc654cf9871"
}
REGRESSION_EDITS = {
    ".github/workflows/regression.yml": [
        "dcb3f117e5b9322dba5d4b9e13f961e52deaf7943476b595345e2ab1a1dbd4b3",
        "0769a29861217391129c55217a13920212c93c330fc70680e8342965f4720e5f"
    ],
    "checks/regression.py": [
        "c387988682b79e55d371bdcc5694867a2d8f010dc8c49fc549ed796c810233e4",
        "49acdec1f916f1e5700d8429107be364309299eec9aa3042f2580091a7d3c83c"
    ],
    "checks/suite.py": [
        "d682f2bc6e20cae4d3fb341d3a5ac47ea2c40e3520904a1783ed9fc767cf9163",
        "8922e23f7a84a569f57ba4ce419f7cb34981ce4a1144ebe188bc650fcaf3e29d"
    ],
    "formal/reports/broken.json": [
        "85036e9b3d3486a9d663dd435eafc009242eeacb4f39297393d8be6a32a98b54",
        "1b3f2f187f63c3e1c3f5344e5a7140a7269566756805162864948997e02dab60"
    ],
    "formal/reports/prefix.json": [
        "17f78a7c253351d40073ded8c29959b6271908b65a1f18b9515eadc654cf9871",
        "3497395ff2878b882841ec719b48163d65337988804f59e7b33cc1f5653177ca"
    ],
    "tests/test_traceability.py": [
        "e9909836ff270bcf44348d1e3a363ab1719ec4a0c72396368af23fe222c27f7a",
        "2fb202ddfe9af61adaf521e1d1315d344102ef468a5aa24ab4d82007ee269f06"
    ]
}


STOP_SOURCES = {
  "core/guard_state.py": "62a78beec6f0ade4fd53b7f6ce3046ae49c23385ddf0dfb9261df27be98c1da4"
}
STOP_EDITS = {
    "checks/m1.json": [
        "e27eeeb63480e166677bee665b1cd0d3300874d9da7421f94ace87687383c76f",
        "d82caa924a8bc80f8f4abd3f8be6e020f1339bd7a5bb0b1a9cc1b3328586cc3f"
    ],
    "formal/isolated.py": [
        "24e6b57767e6b81f1a0b06d9b8e2e989f7dc49503cfa3d4b9d56ceb3f3c12a4c",
        "c611bfa42a39710077f8cf8ec60575607d87d63d5153fafaf810e11b5e277321"
    ],
    "frontends/guarded.py": [
        "8cc42630fef579065cd1298a357016ed3f4594354eb2b099c4d3125d52b173b6",
        "c7e3878060a8c8a25c85f5773c52969a02a0ac4441dda826e9a6a4252c3b668e"
    ],
    "tests/guarded_linux.py": [
        "f86bdf729c8a2092f6b198c8a770e89be58dad83dfdf58d82a4095fd554ad0e8",
        "8ffe956082748d04e00af92b1b3b9119e8999c5c524adbd6df1c4c0a7d641239"
    ],
    "tests/test_guarded.py": [
        "b8b6affc49059d213cb8825dbeeb51c43d40c8ffeb50adb994f588c42d039568",
        "c082185313c05779945664985b96d5e80f2086f5386136b6a927957ae7cdc897"
    ],
    "tests/test_m1.py": [
        "7fc337284cf9eaf5a5d68a46542726c02ba977e86967fb53c4ec1205249e9d0b",
        "ebdb8c823d07311d98fe6f8c75a5e471487790a2d24e9c77dcdd39d075065bf9"
    ]
}


FRAME_SOURCES = {
  "examples/tasks/pack-table.json": "c3c3a5d280d5ed4d738adb266f04b5e245ada124303653b8d02691e5618bed25",
  "tests/test_loop_frames.py": "ecc17bb857735c0de14c034c736b08bb02d16c5b03588a408130d32a119d7246"
}
FRAME_EDITS = {
    "core/dependencies.py": [
        "2e66ee430d931bf2885768166f0f1a3d9b02b5f12c4774ef07dc79cd1205ccfb",
        "a026ea6632f915ede0a018a29154c554a7d3bee9c34a4185e7795e1055c3cfc3"
    ],
    "examples/program/knapsack_dp.orp": [
        "e0a691e6e0604c22c372fd3f8a10d8066b962ece24c900c3faaf39b3e0831182",
        "7d81f8567f31f3cb03c1ebed71d2ea81a0b0de5d0be808d0e07ecd60053d7e66"
    ],
    "formal/ORProof/Knapsack.lean": [
        "21be7e831c54bbcf42e3e2f2dff8bbee063f2f235c927faaa62122569d3c5831",
        "83d033c3b0916f198498bd654d0d3f9fe2a72df228b2828d8cb2617a1bf96344"
    ],
    "formal/local_goals.py": [
        "817b0448bc5da38e6ab8b2cfdb68cca80d11b50556af77f0dabca3f209481b70",
        "8a4748ab55ea84ce0f4a151f224354d1fb49076d002dc00a54e962de19c04a05"
    ],
    "formal/local_proofs.py": [
        "d5fd948f8a2b0e0bd948e3d2c5c8141aeb877bf746985efa9629f0ce92539e43",
        "78c2f4ec7f591c7be209a170d7aa4e0671f0415e46b9ad1d6037883820c2c241"
    ],
    "library/knapsack.py": [
        "f22a421d492d31c609959f80f6efe9ce3608616d392b14d689e4b8978bf6d5cc",
        "5eccb7d80f3ede9a4e68f04cf38be6367c4cd40ca63ff6de18ed65f8fee29881"
    ],
    "tests/test_knapsack_proof.py": [
        "a6ed97943119a5102c7bcde5745b135f08cb58ad0e5557e36123d761cf38ec79",
        "24f5001e4e67d39c52a07b31bd5158fe1e0451bed55f418dbdc05e6204a161bb"
    ]
}


REVIEW_EDITS = {
    "checks/m1.py": [
        "63950abd29abf51e756141a52cfe13bbf400be33243543c592c302dbc1121214",
        "6c1921e672245f29253c8b5ec7c8e3b53deb34b1c06776d43236ee21d57677f0"
    ],
    "tests/test_m1.py": [
        "ebdb8c823d07311d98fe6f8c75a5e471487790a2d24e9c77dcdd39d075065bf9",
        "9d972e8de794a6b6664ef16ee93bfe81d75d7b716272ba253b3bac530cfc8ebe"
    ]
}


TABLE_SOURCES = {
    "formal/ORProof/KnapsackLoop.lean": "afdcb2c1f6716e3537aae6e79bbe64bc6d304db58f65f93ce1628ed0a81d6dee",
    "formal/ORProof/TableLoop.lean": "b05b79cd5204d9f3f28da735ba07cdc3b52c239e2e3f027d26546385881d17ba"
}
TABLE_EDITS = {
    "library/knapsack.py": [
        "5eccb7d80f3ede9a4e68f04cf38be6367c4cd40ca63ff6de18ed65f8fee29881",
        "fae6102e714e90f1970f25ee41fd9a6a9952f82bd9e067379b892969eed0141e"
    ],
    "tests/test_knapsack_proof.py": [
        "24f5001e4e67d39c52a07b31bd5158fe1e0451bed55f418dbdc05e6204a161bb",
        "2cd4ad292c78c93322d51a489e6e5ab416f19defdf1c2010d080585ecfe3d1bb"
    ]
}


STRUCTURED_SOURCES = {
    "formal/ORProof/Structured.lean": "6d324c674710079484731a75dfe5584575bed0b8234f2ffd8f5df8c752467b19",
    "formal/ORProof/TableCorrect.lean": "a9faf6340a60992bc8f12382888b398f23cdc59f476ac7e2c35a2dcd4f5c714c",
    "formal/ORProof/TableProgram.lean": "d0067fffc313c004e62f80bb4e5c2f3d189b5899775f3ea47f214a6dbc7b7cad",
    "formal/structured.py": "529b829656bece4ac1dc01534876bb95909dc19491b0ee2533e7690455ad201c",
    "library/table_program.py": "d01b27a12d9a7df77c6eea3af5a20f1d2f402f5d13cd3766e15513ca3edc2446"
}
STRUCTURED_EDITS = {
    "library/knapsack.py": [
        "fae6102e714e90f1970f25ee41fd9a6a9952f82bd9e067379b892969eed0141e",
        "52864a142a297b6b1a044f09f16710b7e46ced8d5ca946bfba71185451d5ca85"
    ],
    "tests/test_knapsack_proof.py": [
        "2cd4ad292c78c93322d51a489e6e5ab416f19defdf1c2010d080585ecfe3d1bb",
        "1bde56be0496afb3e2c0663c1c0032be3ae0b9fdf848c989d0c1cff01a9feb1d"
    ]
}


SURFACE_SOURCES = {
    "formal/ORProof/SourceWitness.lean": "71753efef71ec91c5f5d2383c059deb98831c1f07ae75039f5f197f219a41992",
    "formal/ORProof/TableSource.lean": "9baad88c74d49dd930f567ce9f5b7333e45acb7602d898794fb4a56a9f64125d",
    "tests/test_source_program.py": "9c55386028081ceb89aca84cb191963b61f6629642b6882d0d6426b027be4c34"
}
SURFACE_EDITS = {
    "library/knapsack.py": [
        "52864a142a297b6b1a044f09f16710b7e46ced8d5ca946bfba71185451d5ca85",
        "4a698ba00f7c89db93a140e7a1bd916a9913f3a629cf003f0f72da423bb2a679"
    ],
    "library/table_program.py": [
        "d01b27a12d9a7df77c6eea3af5a20f1d2f402f5d13cd3766e15513ca3edc2446",
        "4eb83507252c3d9185f9dfcdd0a7a8598847b5ef8647c30a524ec288c0daef48"
    ]
}


CUT_SOURCES = {
    "formal/ORProof/Head.lean": "8f6e2d364f23a767323047b2fe37954959a9be8f67b5336a3c7e0a9fe44e43f3",
    "formal/ORProof/TableCut.lean": "ce6939b31dad4e4b5b381cdd4471d925e3701acf371f65ff6d88d44d4e100931",
    "formal/cutpoints.py": "924ea4ca41ef6980593f14266cd94a1027b4923d04cf64a6987fc20e46fe36ba",
    "library/table_cuts.py": "8723d1fafc52a43b182252914e986548639abe2af669501d55045eb54b1c5551",
    "library/table_lemmas.json": "b255a68eece27e8c62358137d173abc65222400f736488d59d0673f9eef71bbc"
}
CUT_EDITS = {
    "examples/tasks/pack-table.json": [
        "c3c3a5d280d5ed4d738adb266f04b5e245ada124303653b8d02691e5618bed25",
        "eeb2675cfec95c2b6d9d233a5989ebb3e6ca8acc7b78bd2dc42de2a1f5c7c743"
    ],
    "formal/ORProof/TableCorrect.lean": [
        "a9faf6340a60992bc8f12382888b398f23cdc59f476ac7e2c35a2dcd4f5c714c",
        "6c01df41dcfe23724f1dfc21f29d46035bb2f3c2c8032855e0879078d9fb6f5e"
    ],
    "formal/local_goals.py": [
        "8a4748ab55ea84ce0f4a151f224354d1fb49076d002dc00a54e962de19c04a05",
        "67c3672f8b470d8d2b5836023399309d4fb18ceb5d13b4bfeb9719c1e02ab68b"
    ],
    "formal/local_proofs.py": [
        "78c2f4ec7f591c7be209a170d7aa4e0671f0415e46b9ad1d6037883820c2c241",
        "11f14560c2cc218192e16200a5e5a8e70112bed4c314f11bc60751224c651191"
    ],
    "tests/test_loop_frames.py": [
        "ecc17bb857735c0de14c034c736b08bb02d16c5b03588a408130d32a119d7246",
        "31d82a8106caae240abdd9b6e561fddada919c1f90186cb76b0c7c07dca3ffcf"
    ]
}


MONITOR_SOURCES = {
    "examples/program/pack_scan.orp": "998cb2ba1c9691c1ca9d67b615e6b00960002e39a8417e3cdc3162f43ddd4269",
    "examples/tasks/pack-scan.json": "0c81f5ae30392f98e97b483fc1cfa338d6e1e2bd7c2334932c478a58e961e4ca",
    "formal/ORProof/Monitor.lean": "5fb47b52f064d6ce15d99fc15768f45de349067ff856db347cd495d9d01482e8",
    "formal/ORProof/Scan.lean": "68b094081277b5e08f994e70259caccf3f454f27a470f8213023ced0e3c832e8",
    "formal/monitored.py": "ac235b8c6de0db900c84abe56577eed84592af4d9db838a399d85d2275162586",
    "library/pack_trace.py": "fb5e89f16d762200574fc08e5ddbce314cd1461dbd1dda5b2e114633e32771ec",
    "tests/test_monitor.py": "2071e7607aeceaaa6880f110dd1415e700f83e42eefe10bb64f27b06e8f0a629"
}
MONITOR_EDITS = {
    "formal/revision.py": [
        "6438970cd895d5c3ff8e0af9d316b3c66435a868fe275749d832da1d4a10136f",
        "448f7410e1d401c2f5fde7aca057049f9fe964985ba135b6eb7c4fe8e248cf8f"
    ],
    "formal/structured.py": [
        "529b829656bece4ac1dc01534876bb95909dc19491b0ee2533e7690455ad201c",
        "cc863a58a45789e5f46a9170e42d4c8c0cf1a1dcf8d3bc1cdddc2a521ea5c481"
    ],
    "frontends/task.py": [
        "e8b776b09e51986cf62ac8a59d0ca87d367d1cee8f057b804131d5b02c45cf2d",
        "364c322543c1ef77a5b032735e004c37fe5a835d362874babe8d89cdcde13467"
    ]
}


CHANGE_SOURCES = {
    "checks/m2.py": "a068b7644984534f1101a6f2a788e89fe7e15dfd5ddc5606dff9aacfcc192c03",
    "examples/analysis/stream-local.json": "d5180ae48b149f06e96f3623c200ea8e8ba763375648d4b2cf2c7bef6e829a7c",
    "examples/contracts/pick-fixed.json": "9eafe94e670d207b063e2909c7c4ce29fa5696dcf389d5f31b1482a9cb978eb8",
    "examples/program/pack_pick.orp": "d8c24927f3dcb47a12c0086f46d877018c6fe530d826af1b251cdfc2dc1c879c",
    "examples/tasks/pack-boxes.json": "a0ad11cf1fb5d7392ed57bddb5284214697b2d07b0caa52b799b75173cb7f92e",
    "examples/tasks/pick-all.json": "1f2af1fecb542c317aa1167f2b883780e2d62a636ce590d2c78417920ddae1c3",
    "examples/tasks/pick-delete.json": "39f62055e5e90237d23158df0b626cfba7087f9418ad7988978384a7cdbce7e3",
    "examples/tasks/pick-empty.json": "598dfbdb35d9e083bf3027b6f54cd14007ade997f072f44a996efbad0fa05e18",
    "examples/tasks/pick-fixed.json": "1304a1d8dd07c711690c3929a9cc2695eef225c2b9c075fb2c5dcbcbf17ff53d",
    "examples/tasks/pick-items.json": "816482518ec27dc413c368aab32ffc6f449b9a9637816882935b9ad39fc16dce",
    "examples/tasks/schedule-lookahead.json": "f015a56e964e12c382fa8940f275e77667b8437f9cb0e2b3709ef0653ce0d69a",
    "examples/tasks/schedule-stream.json": "ff8e8dc8cbe5c12215c24f14df4c7657f7a509e08ef5f2d22b59b9bb8cd7bb37",
    "formal/changes.py": "97c2a00b2021637612027025d497974cbc7075c0fd9996820ba539b92b961f13",
    "tests/test_m2.py": "3e98b359ecc9ff443f584367050450f5a6da7f0cc925bcd50af0cb48f7bf54b3"
}
CHANGE_EDITS = {
    "formal/revision.py": [
        "448f7410e1d401c2f5fde7aca057049f9fe964985ba135b6eb7c4fe8e248cf8f",
        "1ca439589f13eb080124dafda118f6d5d834fe70f0d066921b6ccfac56c1fd72"
    ]
}


FRONTIER_SOURCES = {
    "formal/ORProof/Frontier.lean": "f2d14050b3af197ce5a3a190fecabde652edb2649509417b1cb43211903b3887",
    "formal/box_trace.py": "5d08120649def458dc99bbc220b813a3c2c3c3037a3658d564ea7346365c7006",
    "formal/frontier.py": "1a206b37ce1c3d5abe984b8ed8400f50bbbc93f78f8074b9f769223ddd70f2f1",
    "tests/test_frontier.py": "58af25a4721777fc7eabcb2076f4fc7424ca7beee506df93c1d57f1b4ef18479"
}
FRONTIER_EDITS = {
    "checks/m2.py": [
        "a068b7644984534f1101a6f2a788e89fe7e15dfd5ddc5606dff9aacfcc192c03",
        "74aa764bf649db51ab87985c1d62ef9d68c1bb08fea94247e5c2b7e7bb3f3efb"
    ],
    "core/dependencies.py": [
        "a026ea6632f915ede0a018a29154c554a7d3bee9c34a4185e7795e1055c3cfc3",
        "ec2ec28ad82df35c36cb1bcdce83a1049f7264b2e66e3842c41e36fe7b7cb6cf"
    ],
    "formal/local_goals.py": [
        "67c3672f8b470d8d2b5836023399309d4fb18ceb5d13b4bfeb9719c1e02ab68b",
        "ef0815c8773fe83712dafdb19651754928e084ab457b2a2290ea485af9b48f73"
    ],
    "formal/local_proofs.py": [
        "11f14560c2cc218192e16200a5e5a8e70112bed4c314f11bc60751224c651191",
        "91923a89e4151bf3820dd543b545efdbae993aa9f3779730857649feb97578be"
    ],
    "formal/revision.py": [
        "1ca439589f13eb080124dafda118f6d5d834fe70f0d066921b6ccfac56c1fd72",
        "32b679eb4f3b8a7ab128e6f7f2e88fa998759a6975aa74565d62b83ec555c0e5"
    ]
}


QUEUE_SOURCES = {
    "examples/contracts/search-100.json": "e1d4cb59101a69ec3ae90106f3b0520bf3e1e0cc70fa63de1a35bebc0ee62f9d",
    "examples/tasks/pack-pause.json": "97502328a9fc3f2296754ef95dd0f4ae6fed2c0c0baf77a9ef2a3c7f3c0af822",
    "formal/ORProof/Queue.lean": "37eaf0867b204b5d31ea2df93c8d1b341f603bf18253b26a7f4ed7673bd399b9",
    "formal/queue_proof.py": "0b846eb04cf00c1696fcb095835cbd15c029c1d68ef408d04a5577c29d36d3a8",
    "tests/test_queue.py": "7c04cb176683415099c7ad71994a0dd2c364d1624fbfaf2489b9d1a96cad28bc"
}
QUEUE_EDITS = {
    "formal/box_trace.py": [
        "5d08120649def458dc99bbc220b813a3c2c3c3037a3658d564ea7346365c7006",
        "a7b7eebcdbee64f69271cc13b535a46d4adc64610e69ebd4a2fe51c311d0861e"
    ],
    "formal/revision.py": [
        "32b679eb4f3b8a7ab128e6f7f2e88fa998759a6975aa74565d62b83ec555c0e5",
        "fa8cd7fbcda0504f8021df09c423dcb82314d1caa683b966d84ab16e985889e4"
    ],
    "frontends/task.py": [
        "364c322543c1ef77a5b032735e004c37fe5a835d362874babe8d89cdcde13467",
        "870bdcf6b51272c55d7dc857bf749bdd41e364aa6475fd25e6c7a18cedb55f6e"
    ]
}


SOUND_SOURCES = {
    "examples/net-fee.json": "000b0967a222bec3d3ca0d5c07e29be3b7f971e9ff9edc180f6ec1de7d1888cb",
    "examples/net-flow.json": "209675008030025ece6a8070121a931f89be710ca8a9076c0b8bdff98cf08c95",
    "examples/program/breadth.orp": "7ed66ff34a7503225e7bd81dd61fc33f340479eac48f58aeed454dfec19de56a",
    "examples/program/net-analysis.json": "1826a2510846b798501b2d7ae157c816bd5612d97b4caf30950f42b7814452ce",
    "examples/tasks/net-flow.json": "3d77945650e717f1fdc16efacd6883629c2c73e7e53c8f90bf4467bcab0ebdab",
    "formal/ORProof/QueueSound.lean": "f779eb278029fc6f9697594cef07ae01fec7368c1c272686709efa7931ad4244"
}
SOUND_EDITS = {
    "formal/queue_proof.py": [
        "0b846eb04cf00c1696fcb095835cbd15c029c1d68ef408d04a5577c29d36d3a8",
        "17cc9f8d811534185ef005d5d486556c38fd1b8b35f3d08727d2c1928dbec286"
    ],
    "tests/test_queue.py": [
        "7c04cb176683415099c7ad71994a0dd2c364d1624fbfaf2489b9d1a96cad28bc",
        "d3db843a9fadaba5a14b73c4a33b88f411e08454ae696586bb6e6a41feecaec9"
    ]
}


ENCLOSURE_SOURCES = {
    "examples/contracts/search-250.json": "e685e15080fed38518006d45fdf5d4f1501f54f951fee4c7a8b2be0170651b76",
    "examples/tasks/pack-interval.json": "648c24378617265e002b7818e808d9e3fe13875490a7ed799b63c9a39ff3bed6",
    "examples/tasks/twenty-items.json": "741b1eec87956dfb39f0071a75d07619a277027a0fc4566012a2c8760cca9215",
    "formal/ORProof/Enclosure.lean": "8510524e65c75dd1c8088aeddcbd49e8ea4cb9833e76fafe9b778dd5d826e2d3",
    "formal/enclosure.py": "b628b7980959f33e58adfaed524147a9bd9dd486e59aad483bbdb9fb669b8860"
}
ENCLOSURE_EDITS = {
    "formal/box_trace.py": [
        "a7b7eebcdbee64f69271cc13b535a46d4adc64610e69ebd4a2fe51c311d0861e",
        "2d8526b237d7293d464c2fe21774c48811cb36e77976a63962872d14d191c6e2"
    ],
    "formal/queue_proof.py": [
        "17cc9f8d811534185ef005d5d486556c38fd1b8b35f3d08727d2c1928dbec286",
        "8a9c5ff4cd41e19438b71881e456867ae143ca2792ba871c337acbe0f3e7934c"
    ],
    "tests/test_queue.py": [
        "d3db843a9fadaba5a14b73c4a33b88f411e08454ae696586bb6e6a41feecaec9",
        "e0ae3ed12c4b004d8c792420628e234ccaf894c943c7daf4b9758fab0da5ca31"
    ]
}


POLICY_SOURCES = {
    "examples/contracts/search-95.json": "2605a073eb51498a97fee4f7465b43a99fed41f2b2a9511826fa6c9bb7ccdb72",
    "examples/program/boxes-tight.orp": "910561fc6868d05a4451878ca0e5762495df2fbf473501153cf6a79b60590f9d",
    "examples/tasks/pack-95-tight.json": "afc9166f86f559acb3c2e190b85e570653be3803b24aeecc386981475ea5f82f",
    "examples/tasks/pack-95.json": "1ea9c7d1359e659405a6562573bd9408f0bb84b73de04faa4043b750d95cd21a",
    "formal/ORProof/BoxPolicy.lean": "5d32266a4f69b406cafb337e7308f31f5e75e0b97c239aa6add91e7bc51c0799",
    "formal/ORProof/Policy.lean": "7c540c7c5f7d68a90f431ab91690527ea464262e736d379cc36bca41054ab79a",
    "formal/ORProof/PolicyThreshold.lean": "0f342b68902cb8bfd7ee6ff72cae8db48ded68b6af756c191df5a62101e7ceb0",
    "formal/ORProof/PolicyTotal.lean": "2a3d7bc10926caa7696cfe4fe31a42a6cc5ec2906432d03ca75e0b079720ca22"
}
POLICY_EDITS = {
    "formal/queue_proof.py": [
        "8a9c5ff4cd41e19438b71881e456867ae143ca2792ba871c337acbe0f3e7934c",
        "28ac4f4dc4c191e274ac23e32ee9915d96fa37c9fe2aa3bd81759dca24790b43"
    ],
    "tests/test_queue.py": [
        "e0ae3ed12c4b004d8c792420628e234ccaf894c943c7daf4b9758fab0da5ca31",
        "b313dd1c6fa79f341299fc0923c8905e04fa7132158aab1c8efd4ef72d4b3247"
    ]
}


WIRE_SOURCES = {
    "core/wire.py": "68fae3bf00bbed6a3acdc1dcdaa6e2e8c2ce34513f1a551f174a4c0d0e83ae67",
    "tests/test_wire.py": "9520c38d22cd09fa2aa810045ab43563e83b0b776b0b55d9ef1dd15027ef835a"
}
WIRE_EDITS = {
    "checks/m1.json": [
        "d82caa924a8bc80f8f4abd3f8be6e020f1339bd7a5bb0b1a9cc1b3328586cc3f",
        "142f8930944eb499e8d8b9098845dbc3a96b2ed06294a0a4fdb65f5451dbbc15"
    ],
    "core/admission.py": [
        "9f76f8b7b454a04e67bfe048f0c5afeb6c32bc51cd7ba04143d9f3db420526b0",
        "1fc2a5287c82ae65ed51a734ef9a2e5537190867c340f4648bf63b691e815116"
    ],
    "core/agent.py": [
        "0b769ef25c9d6e379a2ec2e098f1f00a1f6cd9201ffe74cb0d183e71e3c374c5",
        "4c95bb28e766d748192f66a893d298d901cbe91d6ee5d6ec32db4548bbf0742f"
    ],
    "frontends/agent.py": [
        "8d9fb1caef4fbd59b79b0851b4e510fc271ba7cd664b8ea2bed082c131247676",
        "89243d77a67ad9f8b8174b0bd77b69adc977e7e76cbc7eaa1e5d8cf9b2c543d7"
    ],
    "frontends/program_text.py": [
        "c97ec6f974fa245ca86840f78b5c134b6926f2057f50d2a37be14e478a5f81ef",
        "a3784d7dcbd5836771f4f2ac8422075d75a53ebb6015629503bcb64d53c19889"
    ],
    "frontends/task.py": [
        "870bdcf6b51272c55d7dc857bf749bdd41e364aa6475fd25e6c7a18cedb55f6e",
        "d40cf4d3622a26dba76d72adce607ca3f08e3674de42a06e9f5355bfbb38cf36"
    ],
    "tests/test_m1.py": [
        "9d972e8de794a6b6664ef16ee93bfe81d75d7b716272ba253b3bac530cfc8ebe",
        "7a6b8bcbd51cd5d05f72cc944981cf447e413742056b68529f590fe04b54bc83"
    ]
}

AUDIT_SOURCES = {
    "tests/test_audit.py": "11289fe8dfc443ed79698872aa35afbd36885500a55778707849a74845124667"
}
AUDIT_EDITS = {
    "checks/m1.json": [
        "142f8930944eb499e8d8b9098845dbc3a96b2ed06294a0a4fdb65f5451dbbc15",
        "ca530c01cc4cc6ec3ab0a099600cfe61532a7627bd31750824b26a3465e7e7b4"
    ],
    "formal/branch_cache.py": [
        "e10fa778833026f2dfa68f35b9d30943d6b8885f6174f2cc6cfffbff56a738d5",
        "cd8707f97b3cf7389099c4298726d687074576bf2e591739fbd7f52b1711b517"
    ],
    "formal/isolated.py": [
        "c611bfa42a39710077f8cf8ec60575607d87d63d5153fafaf810e11b5e277321",
        "7221ff4a06a941497c95ea84575492562653ce10c6ba8009592a6ee1ff24b0b5"
    ],
    "formal/kernel.py": [
        "069bbaa5df7608fd91cb0671f8c89df125aca7550bf9452db0d92cc30ca31dc2",
        "16c564fec06951b6f9a60513361a81107267faaf4f524285b91012769a77882e"
    ],
    "formal/reports/broken.json": [
        "1b3f2f187f63c3e1c3f5344e5a7140a7269566756805162864948997e02dab60",
        "4ab250556fdd1d7fcea6af98bf3e677c18131d238c1905a664843669fb3d2431"
    ],
    "formal/reports/prefix.json": [
        "3497395ff2878b882841ec719b48163d65337988804f59e7b33cc1f5653177ca",
        "f2430eb14694f8a0f3e4f3a5c765e47a8215400bb1edcec651a32039b51165cd"
    ],
    "frontends/guard_worker.py": [
        "53434d7da3876641ff70d37f6da8ef212766db5618a64390b6d61cf695d091de",
        "90541f80204ca29d0bafef47b56bdb57bc741630942497bf687e1a13c381b1f7"
    ],
    "frontends/guarded.py": [
        "c7e3878060a8c8a25c85f5773c52969a02a0ac4441dda826e9a6a4252c3b668e",
        "1c3fa2fc30f0a8743fabdec47de6a4e3eec90ab7fb656198b5e7626d11b5ea05"
    ],
    "tests/test_m1.py": [
        "7a6b8bcbd51cd5d05f72cc944981cf447e413742056b68529f590fe04b54bc83",
        "4b2dc31b65ded6ea9712f5909eaf194b9f7b9e6f7950475f8f2e40244355cac2"
    ]
}


REVOCATION_SOURCES = {
    "tests/test_revocation.py": "cb16d3795515621ca8236388d6f6fb4d61ff653df3d0df1a981b31b9a8f98277"
}
REVOCATION_EDITS = {
    "checks/m1.json": [
        "ca530c01cc4cc6ec3ab0a099600cfe61532a7627bd31750824b26a3465e7e7b4",
        "213060d2b638d2f4820b8c437eaf554d4befa024d891ed442dc7aace7fd1132b"
    ],
    "core/derivation.py": [
        "392ebf7554d6eb16dfe5829722c1b26a530c709b242212fe1cbcdc37b7d84fee",
        "329e44ee2614d53c318af1e599e4a49a1382604eca85f62ff390410b22dbf665"
    ],
    "core/method_runs.py": [
        "e570495896155d1f277f583f3abda6d62345ed122e9c3f434706aff4bb3aeedc",
        "f714d98ebd6ff0ecab82ae4adb15c8cf54d14ef2e57ad288d8e098f5a9818b0e"
    ],
    "core/recheck.py": [
        "55b713e0bea4fb3603042a898fdea121b4bb1cfc3f1026d22ecca774b6ebf4a1",
        "01132689ff7e875d4a3ac6e2cf5c2f46b1fc3284f5407e59020282bdf6942b53"
    ],
    "formal/incremental.py": [
        "f598ff905eb637c32eaed8ad7ba8b83701d4854c153172f31687b9b31a06224a",
        "98514d415a5c3c37daca6dc3f4246cf224259e77f67a60059cc2b98407885eea"
    ],
    "formal/instances.py": [
        "38b4cec7a29a2c16b0f2423acf716aa26ccd025354ed153f0ebcd2053bea1a40",
        "d9d06f6210846ec574a9641d1f5c0a6af7915ddfaf109518aeaf45200b2c6428"
    ],
    "formal/loops.py": [
        "155f8ac949922f2f95dd1cd257e981b9334fe982d6f988c56ea7bd3b506a885d",
        "7884d8d0407adf6d0266921f4eaaa8ed3cf230fef66c55224212b9dfcac23003"
    ],
    "formal/receipts.py": [
        "ff9364d892ef5905b5bc20290a206b80d89875e9118d9a2708ae16dcf3278bd5",
        "d7b74ed55d803400107b7e0d830aa6e23820bc1b2af521a8cf15f4f6336c2146"
    ],
    "frontends/proofs.py": [
        "09077e1ecfa5745f4ac10dd7953f41b2e8676907c6ce40252342dedac17e562d",
        "ebc66498817cd0dfa0df352ce69987c18d9ffa7983beb97990574194801b7f63"
    ],
    "tests/test_m1.py": [
        "4b2dc31b65ded6ea9712f5909eaf194b9f7b9e6f7950475f8f2e40244355cac2",
        "940161ae0b55570b69be8c09e4d3075762abfbb6088afe74b14eeaf39a9d5ea1"
    ]
}


PATH_AUDIT_EDITS = {
    "checks/m1.json": [
        "213060d2b638d2f4820b8c437eaf554d4befa024d891ed442dc7aace7fd1132b",
        "67c8474004830add12219e318195ba1957178fd1a5d18ad5415a7d4b90cb77b3"
    ],
    "formal/local_proofs.py": [
        "91923a89e4151bf3820dd543b545efdbae993aa9f3779730857649feb97578be",
        "8cfa84cbf95af2cc8055c2b8b346692584bd79e475aae77611bd1270862b133b"
    ],
    "formal/obligations.py": [
        "4e77d658c1ad74a8372a663580f1e4866943729a296688b4d12084644cae4b24",
        "c8c29d3e3d33c9116789910df710e569e33bb14c653a9d87789ae9fd6e3de698"
    ],
    "frontends/obligations.py": [
        "3514ad5a942c3908d2d21741acb2629bd9f4d111e2e5b3eef69fc5ec8c76a63c",
        "2706603ff7d310e70301ad4dc73e4a4e221e73e6cc78a27b85d956bc3bd2aecc"
    ],
    "tests/test_m1.py": [
        "940161ae0b55570b69be8c09e4d3075762abfbb6088afe74b14eeaf39a9d5ea1",
        "edc2436160c7d28e081252d105f125cb96bbcdf4d4cdc322c795c6b7b8428508"
    ],
    "tests/test_revocation.py": [
        "cb16d3795515621ca8236388d6f6fb4d61ff653df3d0df1a981b31b9a8f98277",
        "a4883d3a343267cbcc1242392490c8481c0e33fca311098ec6b9002af50a00c3"
    ]
}


GATE_SOURCES = {
    "tests/test_backend_gate.py": "07ba9032438e2fc1397eff2792c0a8185b53da52897bbcb7fe751e89f349d260"
}
GATE_EDITS = {
    "checks/m1.json": [
        "67c8474004830add12219e318195ba1957178fd1a5d18ad5415a7d4b90cb77b3",
        "ba794abe6d22af324881323f818dcf5e8fad45f7176c265a8c04509a5ffbc865"
    ],
    "formal/allocation.py": [
        "111a445799d6bd790f7a196d4a3fe8f58cd79d35dc1f9a55f6e8334c80429cae",
        "e5b89ae2d1d1860c9fdca826ba3de266f515b0322543854fae17c0470ae12ab3"
    ],
    "formal/analysis.py": [
        "cf9119314d305e1af16dce46c48e1ab4e03e8423ab273d737d065cbc32dec8ff",
        "cd9a21176df29b885fc15738249944c74f381e219d6671027d993efe573fb09d"
    ],
    "formal/backend.py": [
        "9393721d113b0d8c0e737b2286d8b1095d71b8ff3ec4526ca3e2936e5edfe40a",
        "3bdafc1445f280255aab1497a3a1265c83720212ae017b8488b03be231d53302"
    ],
    "formal/box_trace.py": [
        "2d8526b237d7293d464c2fe21774c48811cb36e77976a63962872d14d191c6e2",
        "3cd8b84ef9fe11a2b49b73fffb87e293129f4ab9c592042c1c799ce94b99ca91"
    ],
    "formal/branch_bound.py": [
        "65cf9ab3d4ec8a01452b0accff0d0cc5fdce861360c948ba44d1a69d39a4e5d7",
        "7d53fb93b08a0bb33fb47d80ee1eaaa8e0fbe7c0bb27a3eb18587a9338f65826"
    ],
    "formal/branch_cache.py": [
        "cd8707f97b3cf7389099c4298726d687074576bf2e591739fbd7f52b1711b517",
        "f2581bf99efa96a22e5b8faca603e4e7679e3dcc9536d1e316ab247cfc455722"
    ],
    "formal/capacity.py": [
        "40eb129648402fe10aa6e3c357745c308b5f97c0cb11088a32f038b21a5a223f",
        "e492ff1b880a40395fa6b3a0ca1e3dc20c64d40e88a12a12402d8314f6a34a99"
    ],
    "formal/cutpoints.py": [
        "924ea4ca41ef6980593f14266cd94a1027b4923d04cf64a6987fc20e46fe36ba",
        "0f6ca686e0bf7c5a2b4e44af55ac3c41dd67d797c16f3f3caeaa48b915067647"
    ],
    "formal/delivery.py": [
        "34194b33c1f5718780ad85f2d8af8d516f5a175b297bd4f0c49d9c3b842af1a7",
        "fc53df3f799f5a8b5982259a4c077fc639a0788f0383dea8475dcbc963454c7e"
    ],
    "formal/dispatch.py": [
        "a962049c4f78331e4e62a7bf4487e6b77257236bd2dafee64e0bfbf5ea916eb8",
        "964a0cd0052b8954bec924ef23cb10de0c07fc6531b26547c7ef8e9f06bb897c"
    ],
    "formal/f0.py": [
        "abda30dca4538977cbd7aa0298f534e3b9449ba39a3a67b8640603f725f22980",
        "4094732e0ca9d09e561be465db7728113c3e3c11ad848feaa956f94c8dd9245e"
    ],
    "formal/face.py": [
        "963b52f034ff0727536037aef890ab0e73c496ad4eeea75c4ba9e7cfb80083d0",
        "7a393d282931e2520412efcdb850ebec8ed1818a8a78784e25826738ed2264af"
    ],
    "formal/face_link.py": [
        "d7e96c4e136874c583183129d7cdbf2bd7fa06ea2a3eaae4e36355d796835652",
        "109d25063d9952fadc8d75c51a381d533c20e97ead590b24cf0650b67db435bf"
    ],
    "formal/fixed_map.py": [
        "64b5f9d4ad1af366092744c0fa270aae5b2674194ade69f24ebc770b7c42fcf8",
        "993f1259a66601a6ed151f1bc07c7c23808518bbee59c55e3db3713a1ff8f624"
    ],
    "formal/frontier.py": [
        "1a206b37ce1c3d5abe984b8ed8400f50bbbc93f78f8074b9f769223ddd70f2f1",
        "ff85ee3c07a0fe852cae377eb3265ee9197cc2f7d007c861e3f3b1824ad34efa"
    ],
    "formal/gap.py": [
        "56b9ec47cadb8a42c29fbeea2ef24eae54483a33b23422681f1f441fed0d5615",
        "9cd381b56a8045771716d9cb249ad0a7e71625e346ef628293aa969e20f81945"
    ],
    "formal/incremental.py": [
        "98514d415a5c3c37daca6dc3f4246cf224259e77f67a60059cc2b98407885eea",
        "d5960f685889546a340f3bf3160b9fcb97f4c564c834fdd907a018567d257a84"
    ],
    "formal/instances.py": [
        "d9d06f6210846ec574a9641d1f5c0a6af7915ddfaf109518aeaf45200b2c6428",
        "fac83ead5a81ae9043466a6576609c845fa1090f5336af27b59f834f06a9dc3d"
    ],
    "formal/kernel.py": [
        "16c564fec06951b6f9a60513361a81107267faaf4f524285b91012769a77882e",
        "e2a1cf9d1f144523d8dbc44dc758114da12b80bacf8417664fb5ede7f2c340e3"
    ],
    "formal/loops.py": [
        "7884d8d0407adf6d0266921f4eaaa8ed3cf230fef66c55224212b9dfcac23003",
        "ae03eb30b88cd77983b1d282c022ad59004cb5cc3ff82225b13a71a9324a5ea1"
    ],
    "formal/mps.py": [
        "6e12e004db26c4684e11b532c5c6163bccd55cfc0bdb64e34c790dd75bf7714d",
        "8ce5eb9fba099ba40f43f3e564ab9017581fe9954797a10fe9f54aaac1807826"
    ],
    "formal/obligations.py": [
        "c8c29d3e3d33c9116789910df710e569e33bb14c653a9d87789ae9fd6e3de698",
        "fd67bc997b073ac046bf3336bcc8c4346d842c45bc0effb52266ac06934a6972"
    ],
    "formal/projection.py": [
        "3c4277416bfe8f79d6e872a1557ab6e6a84f432e4b90d5b9b7e10248a578f398",
        "c96264c7fd50c707cb36a18996733affd8ea687e4a6ef6e1465ff88ff4e16b5f"
    ],
    "formal/queue_proof.py": [
        "28ac4f4dc4c191e274ac23e32ee9915d96fa37c9fe2aa3bd81759dca24790b43",
        "b066ddf890cf608d897e7c5a62c5594830d3033863f4883dd6d7f67e1c773ae8"
    ],
    "formal/receipts.py": [
        "d7b74ed55d803400107b7e0d830aa6e23820bc1b2af521a8cf15f4f6336c2146",
        "ff9364d892ef5905b5bc20290a206b80d89875e9118d9a2708ae16dcf3278bd5"
    ],
    "formal/refinement.py": [
        "639985be80b27d8f5aa1b608fcb25d5b569b053a92121574447866975331440c",
        "2fc7a5a5ed15cfd28b3c759aeb182ac0422e9c23ff1d983125a3e249518d7bc5"
    ],
    "formal/relaxation.py": [
        "4ff334038c241095a929b65acf4fcb39ccb64facaf6552f62a52186fd5b6d6b1",
        "93352268ff85ef472e9a9d9894cba72d7d3239ac9dc635cf6b5802cb3e250df0"
    ],
    "formal/reports/broken.json": [
        "4ab250556fdd1d7fcea6af98bf3e677c18131d238c1905a664843669fb3d2431",
        "c15e6b23378e3d4ec43d9c24c05e6fef6e26b5c7760de229743ffbd61feb1689"
    ],
    "formal/reports/prefix.json": [
        "f2430eb14694f8a0f3e4f3a5c765e47a8215400bb1edcec651a32039b51165cd",
        "acf665825797978e9649ff3235ecde62dea242c507d7ca9822ded0c7150ce9c6"
    ],
    "formal/reversal.py": [
        "d6e1197eb24c875ef184f7b86a8e1a617a609063268587c9aa46edf7d905d569",
        "663f6ef7d35ac6605073871691efa7f8d176e67f9f643ee43cba06873f5b7b29"
    ],
    "formal/revision.py": [
        "fa8cd7fbcda0504f8021df09c423dcb82314d1caa683b966d84ab16e985889e4",
        "8e9d11c00f13e248812c596d913e8399b239b60b7c57fb42049a60d100264cea"
    ],
    "formal/semantics.py": [
        "4e32ea5511d1257fb7725c9ba1373de11b7dd5bf4d69df11ed290f1d1508ef69",
        "35ea45b6607bcbf58a0ce08977ab6eb5c84fcc455032211248ee475a5e5ace83"
    ],
    "formal/separation.py": [
        "1c572180dad0e70de591fa2cae897dcef117c121f7489561650afd318b3d0ded",
        "dc0a83eb075288f472713f5b1e53bbe1d8c1083372c05017f4ee3499340afa33"
    ],
    "formal/strict_bound.py": [
        "2414514640ae2077c8b8083b25e9762b719028f2aa34e6decc0530db658deeb7",
        "b32595183a496a8115643afd8b14b03def9c3ff2e91d096f5c7a6132783abc47"
    ],
    "formal/structures.py": [
        "f323503e9af72b9e4e6c815a5e2201e34192731ca0ca58defaaab0e8c72a0c2d",
        "c08ff535d7ab5b67acb89e85d8e99ba178011dffba3f8f16322fcec221b68364"
    ],
    "formal/symbolic_map.py": [
        "cbdbdac7c89cdd2cde148a2139de0c734ac2ac89f281fd79c9ea7ce6a8a699c6",
        "5dc95cba93d232c03f12dc91fb1bf069104269536a2e8c291f3decc87d47a55b"
    ],
    "formal/transform.py": [
        "168ef7662812b9dddc0dc919eaf049e335b57320ebb5e9f34894c25e4c6f7e60",
        "96b483237d02e64c23505ff631b17ba4a3f4030e542a3a0f5adf185512e0a4fd"
    ],
    "library/knapsack.py": [
        "4a698ba00f7c89db93a140e7a1bd916a9913f3a629cf003f0f72da423bb2a679",
        "99e4b26a41c6203396f8a89063fe5d71b93704e8c882bcd8e1793517baa81154"
    ],
    "library/pack_trace.py": [
        "fb5e89f16d762200574fc08e5ddbce314cd1461dbd1dda5b2e114633e32771ec",
        "6f6ef010bae51b0a06db457ba3e0abeb4b31893420b50c4c5c08290e05aeb6ec"
    ],
    "library/performance.py": [
        "ac60d574c85fbca3905a9b5e63b4efb21e3fa4f60af4ca58733c7d1d22ca291d",
        "be12ebe385d395b4bfe10eef4774a4c287d75944d31dc7991ebffdecb27e7766"
    ],
    "library/table_program.py": [
        "4eb83507252c3d9185f9dfcdd0a7a8598847b5ef8647c30a524ec288c0daef48",
        "52ea6490437d904e6d6bbe926e70c6b0e65682df9f1b0c5c7f7f54afbb438aac"
    ],
    "tests/test_m1.py": [
        "edc2436160c7d28e081252d105f125cb96bbcdf4d4cdc322c795c6b7b8428508",
        "9a46cf269d486fa8d1549c73d467cc128ddc7269f9c11d3bafcff7ca9b880bff"
    ],
    "tests/test_traceability.py": [
        "2fb202ddfe9af61adaf521e1d1315d344102ef468a5aa24ab4d82007ee269f06",
        "a5365db23ccbea004ed3b381df46693f44a850facf311eef55593b628f9e183f"
    ]
}


INFORMATION_SOURCES = {
    "core/information.py": "e9f4b12f7e32d503177ad555d0e020d1ba4a5862ac9dd0869bf451ef9c3836fb",
    "examples/semantics/actions.json": "b55834bea8857e99da3777e0b157dd9afead46dbfde42bffab17967f5596e084",
    "examples/semantics/signals.json": "0aeb2d1c05a5572b66383733f952f87be4b736526d837eb857317b67fbfc0554",
    "tests/test_information.py": "95026486826ed13346799767f7a0b6b7721222393e7ea493f2dbbd0e0a717880"
}
INFORMATION_EDITS = {
    "checks/m1.json": [
        "ba794abe6d22af324881323f818dcf5e8fad45f7176c265a8c04509a5ffbc865",
        "c2f4c4ce0c65bbc114abbdc23ea10d8f5efcad5d772d22a63ea85e8e4ec026cd"
    ],
    "formal/ORProof/Semantics.lean": [
        "7113e0282382df3e7022f105a73320630fa034042390bd136a765ba755fd12bc",
        "75ee111564c82248b437e62e932db578ba72dcc081b8da6f06dad505e4375084"
    ],
    "formal/fixed_binding.py": [
        "1b7ead73e4bdde1c9fc6b620ab042e62009bfabd34de2ab12a5e38add79428b2",
        "a12bfebc499969bb63c0fad52be196db166d813d4d818de2b950e04217314fd3"
    ],
    "formal/semantics.py": [
        "35ea45b6607bcbf58a0ce08977ab6eb5c84fcc455032211248ee475a5e5ace83",
        "a221bc744ed884e54c2914d970ba475bdd2953008433619236c573c0dcb27e81"
    ],
    "frontends/semantics.py": [
        "0735e1c1836cf1d67c7d5d86116f2b94f9fd203e65cadb31d25e5176b9da4135",
        "ee1368d55f79d1237c1e7e12b3dda9a668ec697787ee114a157b4e812b8180e2"
    ],
    "tests/test_fixed_binding.py": [
        "aa7c27d72ff32f178ddb0dd63f28e388cb04e01ab810c589d01f94c61474e6ec",
        "91afab849e639ef16573f81d1b0516df8cb40aa8d88828c6dd107228e9d235d7"
    ],
    "tests/test_m1.py": [
        "9a46cf269d486fa8d1549c73d467cc128ddc7269f9c11d3bafcff7ca9b880bff",
        "98db8d144cb8a88f11290334f576dd478a88dec08c7496286471f0533f63f9af"
    ]
}


RECOURSE_SOURCES = {
    "core/recourse.py": "dd4c4a4030b74c7685b2102de540fc44f684e0404202983e0865551235166908",
    "formal/ORProof/Information.lean": "b3393b9d0ae5a1fc3a02e602df47b0f5146ae22d53baddf29bd54354863eab5d",
    "examples/semantics/inventory-commitments.json": "09cc6d6609caeaf5372018790687ec47d7e70ab82bb941d604237c2899349ac1",
    "examples/semantics/inventory-model.json": "949437575c9d30c8b8c11421ec082f0b71519dd82580847143730b544170b806",
    "examples/semantics/inventory-selector.json": "ed907207789aee20a74158c3d8ed1652fe219aeb04eeb0bd74598f41c314063d",
    "examples/semantics/inventory-signals.json": "efcf9ccb25a34ef4f086df1cc3386b45ee8c598dec67a78c0e41e4603c15eb91",
    "formal/ORProof/Recourse.lean": "dac581ad6f19691c6b4a48f4f0ae5ab6bec17952920b8e16457b587ec757e185",
    "formal/recourse.py": "f4224d9f01f369d7f42c3f7c9ec4792b25f357b5506afb60ca060501916f168b",
    "tests/test_recourse.py": "e20ff0989b7b6373e9eb05c8c9b56021ca3db6d49c16b671d6b4ae15a0bcf69b"
}
RECOURSE_EDITS = {
    "checks/m1.json": [
        "c2f4c4ce0c65bbc114abbdc23ea10d8f5efcad5d772d22a63ea85e8e4ec026cd",
        "e5dfba4b3ab1eb13a6da26951336ddb6f1e8c38ffdd8544131e840dd053c32ff"
    ],
    "core/information.py": [
        "e9f4b12f7e32d503177ad555d0e020d1ba4a5862ac9dd0869bf451ef9c3836fb",
        "b7f567bab71d97070b1d064adbc6faf382a47ef64f34d2dac82fa5981a8abe81"
    ],
    "formal/ORProof/Semantics.lean": [
        "75ee111564c82248b437e62e932db578ba72dcc081b8da6f06dad505e4375084",
        "7113e0282382df3e7022f105a73320630fa034042390bd136a765ba755fd12bc"
    ],
    "formal/isolated.py": [
        "7221ff4a06a941497c95ea84575492562653ce10c6ba8009592a6ee1ff24b0b5",
        "ae8d228aa306513037baf2c0f6dc7364678101782c59f2deea0d4a4ef7df871a"
    ],
    "formal/semantics.py": [
        "a221bc744ed884e54c2914d970ba475bdd2953008433619236c573c0dcb27e81",
        "701cdf6c93ad1beb33cde874b17e431fedd6daa7c3f06de6e5730d68dadcec57"
    ],
    "frontends/semantics.py": [
        "ee1368d55f79d1237c1e7e12b3dda9a668ec697787ee114a157b4e812b8180e2",
        "62fe0bec24e5bb20b6f4096ec150c47a18e0a31bef54781e66ea3912425d0f82"
    ],
    "tests/test_m1.py": [
        "98db8d144cb8a88f11290334f576dd478a88dec08c7496286471f0533f63f9af",
        "bb6a478af4d1619c9d5fa9ec19317e89626b5bfba5f69a6608c32c38657765de"
    ],
    "tests/test_structures.py": [
        "589ddf617cedd654a6baa621ffc2e67a358c0a9e7a5d30b7bfb8955eddc3bbf1",
        "1d6706857e160e31f7d2c2504d303e8289754107f276b9256d23111c5a7f8761"
    ]
}


REGRESSION_AUDIT_SOURCES = {
    "checks/audit_log.py": "bd8f0ea002103e7184b8221eab1a109cff91b736d75fb2635d4d4a8a79cd8787",
    "tests/test_regression_audit.py": "79309adcc9aed0287611cb3cd7b316b5db98e54d405f6e9ca2fb13f3bb0676af"
}
REGRESSION_AUDIT_EDITS = {
    "checks/m1.json": [
        "e5dfba4b3ab1eb13a6da26951336ddb6f1e8c38ffdd8544131e840dd053c32ff",
        "e8ca92da12770f20ac0489c48f55b3f5b976b7990f2c4e768f96eb0155576ef9"
    ],
    "checks/m1.py": [
        "6c1921e672245f29253c8b5ec7c8e3b53deb34b1c06776d43236ee21d57677f0",
        "4cdcebd7df46288762ac674f3b66307b4a32fc2473782eca43f51eefbe6677b0"
    ],
    "checks/regression.py": [
        "49acdec1f916f1e5700d8429107be364309299eec9aa3042f2580091a7d3c83c",
        "ce96287dd65287ca40b7f36129e7e281186d1b56757c57dcfe521df5206432a5"
    ],
    "tests/test_m1.py": [
        "bb6a478af4d1619c9d5fa9ec19317e89626b5bfba5f69a6608c32c38657765de",
        "0d57f35d6eb2f9cf2a458f1b666748ead29dc526bfe6395d23f36de25e2ca5bc"
    ]
}


DISCOVERY_SOURCES = {
    "core/synthesis/route_search.py": "fa091fd9ec9c35a2167db6790d4d642b571351502b89a0984de4a571b6deac6b",
    "examples/research/goal.json": "25af70b9662edbdd6bfeb7a0bb9f6db4ab2f73b55b9fe85cc04c973c43ecf66d",
    "library/cover_discovery.py": "70019cb5f18efd5eae678538661fbe1aa9d7a282475015cfd987f71d7489af91",
    "library/cover_methods.json": "fce6400e4981d7dc56b685d9029ec138aa714031863d81e0f2a03fa69d0fdf19",
    "tests/test_cover_discovery.py": "ac9d962efb81e1d3147b9e24697bbdb2633042579afe8a4bc2c9e734b29747e0"
}
DISCOVERY_EDITS = {
    "core/synthesis/branch_methods.py": [
        "79f278ad8eb7927860cffe67e3fb9111ab1416dffe6d03da1ed11941b5ddc838",
        "d3435359dc6903cbdcc340d2963b8eefb9d7ae99834dcc6f69164bcce2df29cb"
    ],
    "frontends/branch_methods.py": [
        "e91a2b7a3a44668aeb01e038c36d705eea22216e17dc49959055039e654c8f3a",
        "f3aea23364edf19eaca1b5a95509f71bf4712d1931f02f49c045a56999fa9572"
    ],
    "frontends/research.py": [
        "8f548b93b929bce856a5a625912301f1a29c75323836168718dbe54704e3470f",
        "94b8677edb22c8184053b4943162754d99a12debf6c90c14fd66b97a3240ccab"
    ],
    "frontends/strict_bound.py": [
        "1e28ea370dcd63e588a36d7367021f370b36c696f19e10ce04080e3c1f6709c9",
        "0eb77a271dd37063e3941f1c82217b7e58f3e6410ae8a2441e2610afb5ef9101"
    ]
}


PRIVACY_EDITS = {
    "checks/m1.json": [
        "e8ca92da12770f20ac0489c48f55b3f5b976b7990f2c4e768f96eb0155576ef9",
        "e7c6df20564a6fb30a18a324c5e1a406ed2b649f25bf0e75f6336e01049ffa0d"
    ],
    "core/agent.py": [
        "4c95bb28e766d748192f66a893d298d901cbe91d6ee5d6ec32db4548bbf0742f",
        "faa574c8ba55990a937a2b0963962cd918a9ee625abd3c6b09946f737bb48145"
    ],
    "tests/test_agent.py": [
        "45a78099cce1562f8743d64d2f079b8705174f3eee0809e9201698a777f0abc3",
        "0afe21b4a87f727f68fe19af1ee65551cd259a4a455082e39b0019439b0e134e"
    ],
    "tests/test_m1.py": [
        "0d57f35d6eb2f9cf2a458f1b666748ead29dc526bfe6395d23f36de25e2ca5bc",
        "46db388f0cacf3b0a852df3584ee56afbee89198b5374257fd58ef1f8c1e21eb"
    ]
}


HOST_DIAGNOSTIC_EDITS = {
    "checks/m1.json": [
        "e7c6df20564a6fb30a18a324c5e1a406ed2b649f25bf0e75f6336e01049ffa0d",
        "211c7fae483295b16d9fe3bcff3c587e10d8985006cb999745feb76928adb48a"
    ],
    "core/agent.py": [
        "faa574c8ba55990a937a2b0963962cd918a9ee625abd3c6b09946f737bb48145",
        "07774cd95da66a3b574d19d3d5758c33fdc06275641c5aeec6736704c3b2ccab"
    ],
    "frontends/agent.py": [
        "89243d77a67ad9f8b8174b0bd77b69adc977e7e76cbc7eaa1e5d8cf9b2c543d7",
        "597170a31497de7dbf9e81b0e991cf8745e07358ea47a86e0a2d235c87dc50d0"
    ],
    "frontends/branch_agent.py": [
        "ba3220d9b147d1ce7488fa08dd0724bf122134af67e9a7cec8905a24e156a104",
        "e3456fe8015f33e4440f4b5e3c3112a843cab1778bc11ad0fef76688eb1501d5"
    ],
    "tests/test_agent.py": [
        "0afe21b4a87f727f68fe19af1ee65551cd259a4a455082e39b0019439b0e134e",
        "00a356d9b4875b47caa2434f1b204db3bef2dd0c12e3598c077f5e8a25053831"
    ],
    "tests/test_branch_agent.py": [
        "2f3951c9ebcfabd7ba1e718152f997285d66a81fceac462767bdf8a6f457508a",
        "f64057d5cf608368db4a3663c257e08ffde56f42e57424b65a2ab9c4f80547ff"
    ],
    "tests/test_m1.py": [
        "46db388f0cacf3b0a852df3584ee56afbee89198b5374257fd58ef1f8c1e21eb",
        "733fed92129aa3304d2bf164184287a27b45232a758aada2c1966433af502263"
    ]
}


TASK_DIAGNOSTIC_EDITS = {
    "checks/m1.json": [
        "211c7fae483295b16d9fe3bcff3c587e10d8985006cb999745feb76928adb48a",
        "baf439c19b4bb735ed42128cc9322269474403ec178e0f3b5545402409ba9c57"
    ],
    "frontends/task.py": [
        "d40cf4d3622a26dba76d72adce607ca3f08e3674de42a06e9f5355bfbb38cf36",
        "06fe1fedd0012787ee01daf31f453839a3626b3976f4e8acccd7515f5606e7a7"
    ],
    "tests/test_m1.py": [
        "733fed92129aa3304d2bf164184287a27b45232a758aada2c1966433af502263",
        "e03e98226813fd3122dc847898a69f7693908de270d5aa0512d5f2fd98251332"
    ],
    "tests/test_wire.py": [
        "9520c38d22cd09fa2aa810045ab43563e83b0b776b0b55d9ef1dd15027ef835a",
        "79afac64e9a44f2a0efa9dc2d4b92ee0f0d5831e515b04c8eb0c1b5827aadb6d"
    ]
}


BRANCH_CLIENT_EDITS = {
    "checks/m1.json": [
        "baf439c19b4bb735ed42128cc9322269474403ec178e0f3b5545402409ba9c57",
        "21ee0827025f6349571aacb9ba9ce712851c0c5aebf51ded73d5603a268ddd6f"
    ],
    "examples/agent/branch.py": [
        "0bb8fa0046e5210d5332d9ed8e6ca51d313ed5619494b1df570bbbe7e34ce4f8",
        "080a625fffa101fdc39a598450dad9e0db666f5ea8731cdf0f962f8e7e942524"
    ],
    "tests/test_branch_agent.py": [
        "f64057d5cf608368db4a3663c257e08ffde56f42e57424b65a2ab9c4f80547ff",
        "515627c85421e88940314c20ec93a947da472e0845cfa3a64638f1a89a3b4b1f"
    ],
    "tests/test_m1.py": [
        "e03e98226813fd3122dc847898a69f7693908de270d5aa0512d5f2fd98251332",
        "33687f8993742d74646d9406bedc93e65f1b2751155a971d822fe693857baefb"
    ]
}


HANDOFF_SOURCES = {
    "AGENTS.md": "ea0f2e32e54f259223ad7339185354813cfae74e679ea3fac4408abc3a68dcde",
    "README.md": "31cfd5a25b78cb643ccc32618c8aaa0fa11c642e89d622f8f3cdabc0ebbd44bd",
    "checks/Nonattainment.lean": "e8ddb48770f1cfe2b444b569c37d4dd633e91bb3a1465a08ed2e6f98573a0c33",
    "checks/acceptance/__init__.py": "83321c8331bdadc96ea1a9f286b7a873634547f6b02196125d6e2eeb309e8752",
    "checks/acceptance/__main__.py": "914f2dbe7653d9665ffb8132d801b3804432ac98ef2958490a12b22060b97b90",
    "checks/acceptance/agent_checks.py": "610db40889de4f78b702a9c33641a5d43dcc3f0c402fcdcae94ceaa70d0757ba",
    "checks/acceptance/candidate.py": "e04398dc96dcedfaa7d09454da88b31e061fc89b3d9308fb27cd10fa8c178046",
    "checks/acceptance/controls.py": "3e5079dd4b2ffc6c6eb9197ae7f1c713526b2175ad0e228d918821c647bb9893",
    "checks/acceptance/decision.py": "36a6ff5afaf9999d2e506beec45a746494efc08933c9e0034640e6a407189463",
    "checks/acceptance/evidence/495e294/audit.json": "43d0bdb352807f1261d7be3a539c62a92aed1c16e3ff32552b7aae762c66e053",
    "checks/acceptance/evidence/495e294/combine.json": "8dcf6c1959dd2c86ca89b1c102670715bddc05b9555cef62e06f4267f2a25ab0",
    "checks/acceptance/evidence/495e294/inputs.json": "6627e7aa65fde17eb6990fabbf8384eb620da525dc27944e6b875ee0524982e5",
    "checks/acceptance/evidence/495e294/linux.json": "91eac0ba6f3816465700f5d27f2890689285c83e90cd28be2f2b3412b6f99ff9",
    "checks/acceptance/evidence/495e294/portable.json": "0b624f756b5c1d4eba90963d9e6dcf429fd212672d211c9778186c6df9c95188",
    "checks/acceptance/evidence/495e294/tasks.zip": "78554e363577bbd9ca306ed1c047e5eb5972b890087e8e901da5064c9893704a",
    "checks/acceptance/evidence/495e294/workspace.json": "6d436f0650cdaf2a3152837d6be5ccf4b041233ef4015cc936d97d59b9966faf",
    "checks/acceptance/evidence/69fb53a/combine.json": "9dec6a70a23d0a746fb9f97e0cf7ae3531f8a7762d644f369ca87cd368ba7f53",
    "checks/acceptance/evidence/69fb53a/linux.json": "0cfe0b13c61ec8ae3f2ed65d036b70560502ea86ec63309027331a690841b812",
    "checks/acceptance/evidence/69fb53a/portable.json": "727dd57cd813b4797f81623132352f83f26cbaef221b3479a67b26e7289f1753",
    "checks/acceptance/evidence/69fb53a/workspace.json": "b85786f498005030214fc828f2cd1cc3ddefea49ecf01882584e64eca758f2a0",
    "checks/acceptance/evidence/bcee359/S01.json": "98027a9af578ff7d131cafb28a1a08b63b395fdd16017540c2945dc4ae62da9f",
    "checks/acceptance/evidence/bcee359/S02.json": "4008878ab880ceba815f29c41894d85268cbce10567b10b70390161d47e5f99f",
    "checks/acceptance/evidence/bcee359/S04.json": "5ea43c7d7d46ba5238caf91ad6448df37a4e78a230a0b05ac7304d257fbf01ee",
    "checks/acceptance/evidence/bcee359/S05.json": "cde5d2971fdb09c6a1528dc79b5e5ba956d11d715a81c0fcfc5279761fb51557",
    "checks/acceptance/evidence/bcee359/S06.json": "5ae128a86839bebf4c524a01344b0b1a4f6703e3d5d2e5f6c3a80b02373bbac1",
    "checks/acceptance/evidence/bcee359/S07.json": "da480b07333e3dae73e7ab766f652ebba2bd7451c403484e145fe610c1e2c987",
    "checks/acceptance/evidence/bcee359/S08.json": "ec8a0cd4312109f494ac12e213d363551329beac6c1580cc1c883cb2512d1f31",
    "checks/acceptance/evidence/bcee359/S12.json": "4546034392e2d62234aa10ca35a704284db7caefc18558228bed3782cd85363d",
    "checks/acceptance/evidence/bcee359/S18.json": "da0728c9d820c430f7aff4ea0fa07372a3d3fa4965df8406e7786ff3fe80a781",
    "checks/acceptance/evidence/bcee359/S21.json": "4ed62eee08de9da07911b1e51062207656b3474c90787b611b1034e5e4880343",
    "checks/acceptance/evidence/bcee359/S24.json": "7a6d85a4d11e743fa0d20185f83491c2b8000811c99492f7beddad68a37699b8",
    "checks/acceptance/evidence/bcee359/S34.json": "3127043d6cf4022f5e8425395b816a5e1999691ada1b29a2cf96c6f290e8b504",
    "checks/acceptance/evidence/bcee359/algorithms.json": "4d288e414e1b40ebdf538551e4a2360f9795c81696ae2fb84f7a19d5e15c0ab8",
    "checks/acceptance/evidence/bcee359/audit.json": "58834b8a1fce1aba485a732193a3ccd17b99263ef5348095ba589fbd7bfb900a",
    "checks/acceptance/evidence/bcee359/combine.json": "548741b16cac6ee06e002aa6a65b08b3d5585658d99ad34281eb83ecfa459e05",
    "checks/acceptance/evidence/bcee359/inputs.json": "6afd783f53d3381566d9546fc87b88c9230e54dfa5b98ce2ead1549ee86e528a",
    "checks/acceptance/evidence/bcee359/joint.json": "71c092d027089ea81e27bf125fe6afbb0b6774cc0ab99f93bec0f0af1944f04d",
    "checks/acceptance/evidence/bcee359/layers.json": "91f5a58b07e668630f7438ee2e803611dc32f171051615a2224c6925642c503b",
    "checks/acceptance/evidence/bcee359/lean-replay.json": "87fcdfe83ef8872277f9d9465c381bf3204dc2481d5347969e86452138bf17a7",
    "checks/acceptance/evidence/bcee359/linux.json": "c728da05f43acbc1ca6c34945a5b3b7b69157bf2e3a1df3bbe7455b234b8f913",
    "checks/acceptance/evidence/bcee359/modeling.json": "6149f1d2a564d0ca367e76914646b5e4ae9d2b14038e02b050fb0f23044d44e9",
    "checks/acceptance/evidence/bcee359/portable.json": "388b18ba012228cb7f3dd3f99f3cb51ce2ff76346adeb03cb7076944bb30c3d1",
    "checks/acceptance/evidence/bcee359/programs.json": "c1593fe25bd705a1c1a5594731e272d08dff37ddfc625bc58ecbfdc17be05476",
    "checks/acceptance/evidence/bcee359/protocol.json": "33203f695ee297cb8e3cb62241dd4d647addfe1f86e10c7eb80f7493468d220b",
    "checks/acceptance/evidence/bcee359/review.zip": "061fa483c449f1aae0b11295a39f15ffb36bd9459921f39362202997e004c09c",
    "checks/acceptance/evidence/bcee359/synthesis.json": "ac9b9a63cf52b105f05a4c5882ee0dbad85218c4794aa2b0a59157344164be68",
    "checks/acceptance/evidence/bcee359/tasks.zip": "adf80b726ad06200802f0a41410442286c974fabd8c96ff9cb73e6c244b553f4",
    "checks/acceptance/evidence/bcee359/theorems.json": "d4e40bdc6a15036a9f0c1143d608847f09156207e251318576cf5617c96d7acd",
    "checks/acceptance/evidence/bcee359/transfer.json": "485d3dcc4011d662d118f0019ad53f615fa7792163d1588c12af2c5188ca3ba4",
    "checks/acceptance/evidence/bcee359/workspace.json": "01c7bfc166d3a562ba1395c20da7c3f69b8d011b31184fe9a404ca52211b5387",
    "checks/acceptance/evidence/linux.json": "4915e0c59b9323400206ce77dfecdecf704a8f93301c2d564c1850324c798913",
    "checks/acceptance/evidence/merged.json": "ec1365e30a2eb049963bda0df3cab4524660d72920554c12322f3074560c9b99",
    "checks/acceptance/evidence/portable.json": "7d3df49140fc8f9c1e7e80ad9143fe1f6336ea4edb39d612e8eb2209aa34fe55",
    "checks/acceptance/evidence/tasks.zip": "456a2fc61cd5f1d8aa50705016c8a53057a61adc64498000cb83b955e1c55404",
    "checks/acceptance/interfaces.py": "241f829024f8f8e63a402b902eeced464322e6352bdb2b525f73c4513d8f49ed",
    "checks/acceptance/migration.py": "89c99f63a51c653037046f194a0f6e61048047a1eff5f4f728add05ec68c2ec9",
    "checks/acceptance/oracle.py": "fd93033caf57f42d7324d07d177a97aee0aae44697c656fb359d0ff08a5d094d",
    "checks/acceptance/privacy.py": "611a1cc81241a1836b4fa2cf495ec6d20270eac9161f63587adfe7ecbad4b24a",
    "checks/acceptance/probes.py": "fbb5c17142374c8f625e2eba06d0215d4ad51b15222158ce3ab2540822b89dd9",
    "checks/acceptance/rebinding.py": "4ffa9580bda87db245c57d91d15f5929631533b3f5a5ae18660e69c99587ed52",
    "checks/acceptance/replay.py": "92616c81a37ba7845e7ac1f76bbbae29b73476b2c56a791905f39ae8a337afb5",
    "checks/acceptance/test_acceptance.py": "3d9a46288d61fbef62422b651145243ab62127a12e4d362fe9810292b64894af",
    "checks/acceptance/test_rebinding.py": "daf15c863ddcbd14c30c1a30bd9afcaef578f1550cea6360ae8ab5d166d0304d",
    "checks/acceptance/test_repair.py": "eedb94e7f8546ae4d63a9f74fe0afa28063fa44d9d58d1d49c996c949b61cf4d",
    "checks/additional_tests.py": "a5d223a9ba88d8ece9a75619e2333502dcbf41c8575ce0fcb365ec8568f0c98e",
    "checks/admission_review.py": "e006e3d3b83eea6727ce7d9f638d825c5c5f5da09e057616d7e2d6f295b1eb10",
    "checks/algorithm_observations.py": "4310826e2b14c19d8974948c9abf0ef1968738bf8e1dd1b62b64753d3bc4d1fd",
    "checks/algorithm_review.py": "768dae37434a4037ccb7248b6fad70d6a18e9cd5717c188b0f3bba723b7c234c",
    "checks/archive_review.py": "13b53321ee79154f26447fcb651dee59a3aa81403848c169baba298d431c2da7",
    "checks/audit_review.py": "b19bb4bfd279fb9fca8abfe26242ad0b4d125027fffb0805cdb89e31df8a5652",
    "checks/bound_review.py": "c0c2903298fbc16581e502f3132d549f42e7c6535c259c3a1bf32eb3b8060822",
    "checks/criteria_review.py": "b10aa2e34e57714f9941d626a2fd0bb5806260ccbb26ba53ad9e80f4017c4c64",
    "checks/criteria_tests.py": "9525f8f9a300412196f34a99aa120a43dbb18b91de8c7550df16c6fadce8749f",
    "checks/input_ledger.py": "2402ef2301c61e25e4ac9760a2607b17c3a1a8ef4ca0dfd26f342ca5435b744b",
    "checks/input_review.py": "3c848873bc6456d26ada4685b591f8577976bbc36e6666fa2291830f45b1ed1d",
    "checks/isolation_review.py": "9171752f23fb4fe174f0ce05a98b9993b549dcb97181cc576cd8af5a8b2271e1",
    "checks/joint_observations.py": "ec9e80c16c69532c51728883a26c345f9f348e08ae445b197a280b91104864aa",
    "checks/joint_review.py": "707901d708e2338f4f72d188f2158955d8982b2368b00046f4ecce5a69da5cf9",
    "checks/layer_review.py": "3970de330bf9d4b3354a56801cec5dc3177764623b5f4a03e9fe97a75cb0cfc4",
    "checks/model_observations.py": "a956a10147418bc3287d60dad146910c6e8a5d6432167b9a8a202fcbe2926cef",
    "checks/model_review.py": "05d22ad6e655aa2e15e357dd4d0c3e3de1c806028110fe29da3e7795d8010d23",
    "checks/modeling_review.py": "42e818778bca6127f1aae1c3af657ef327fe1802d903ecd921d5e3be131bcd71",
    "checks/program_observations.py": "3701d8447119c9df29319bcd8d034b957f9ba5a1104806c4de133e67ebbbb62a",
    "checks/program_review.py": "97a43fed6f7cdb0fbd536d9b399bf5536d0311272cb4289086e5b4a31c9f212a",
    "checks/proof_review.py": "8144b3d101bec0d9f11ae1329fac05cc0664798823892ed6cfd4b071d1f2902e",
    "checks/protocol_observations.py": "1526459d0ad290e2fd15ce3cabf7e230252bc7482b2f5c6dbfab6d886c2d830c",
    "checks/protocol_review.py": "c0a9885da24f7d00769da6862d80cac7ee76c1682da9b540d6b2b2c5bf9c0238",
    "checks/redaction_review.py": "98d4e80792fc9a3481a2263dc18f7c9a84ba1842e44f260e58e83b5f5dc8a1eb",
    "checks/scenario_review.py": "148fd71122e214e8068d23c4c1049f3cc37a37fc5d13831745d29ccc093f8def",
    "checks/suite_review.py": "9a74d55e1adef3ce5f093178dc538beb7d809ab056eaf4976f56d60e6ff9e920",
    "checks/synthesis_observations.py": "2d9b72e87e4c39c2191a16e507467448526f1e581675643bffb4456863802ec9",
    "checks/synthesis_review.py": "63f8a2cc93cd76e5410c2c89dff3ba31dc492f2eef614d9bab2aebc647779bf9",
    "checks/test_algorithm_review.py": "261a74b3ef03614f7d6f6fe6faf3978249e2f6d511d8919154d6064b04fde92c",
    "checks/test_bound_review.py": "ef43206a5a859c01e91f7e32eea7a3edbbc0ec798a23ca3405be7dc9081c490b",
    "checks/test_input_review.py": "c8fa328629f27096b9d64ba4a20e2b25e067df576a7b42281992544a9bbe232e",
    "checks/test_joint_review.py": "9ad790fb20c1b34417fea20e2551f6a7f0eea64d433913f9394dc03797000fbc",
    "checks/test_layer_review.py": "be5893a0f421e63f60b32996d0dfcdeefb3f2d5e13e001319404f7dbde88e716",
    "checks/test_modeling_review.py": "f286b60c43cd79a093f703e999067fd790ffb2f6bf73093c2f8d32fa770ae445",
    "checks/test_program_review.py": "03b3831089397281078fda05562de0063030d2fa6a0c64cc0766f98ccbc9e138",
    "checks/test_protocol_review.py": "52db624d331970c86321750ad52fa982245fbb86c0f91bbf6b873f5e32cec892",
    "checks/test_synthesis_review.py": "cb7bd4517bef61ce2241ed73ce0328c29034eca4c6cf702bdb375b771fd75cee",
    "checks/test_theorem_review.py": "e66c25eaa9f8633500a7de7e2fd0d17f318fbcebf33df240e16e4d110a0697c2",
    "checks/theorem_observations.py": "2525de392016da40f8e1d88303e85264dbdca0cf0103e0044d77108f9ab9ff89",
    "checks/theorem_replay.py": "bb6b0eca72081f43c7004e75d7c42b1210234a6f47486d862a6ad5d0f107d992",
    "checks/theorem_review.py": "f940c494ee2a3ecca9b2e15afc0c1ed768b4bea22f696b0a6b24e0d9aaf051b1",
    "checks/transfer_review.py": "84b38368c08b65301d2b4f70a7283928908f6d5aca1826c6f81726e63e7222f5",
    "scripts/benchmark.ps1": "2f2ccff8c55a47c268d85b0ee94852457c8a8ec5e7f450a9979ef043b9e8b42a",
    "scripts/doctor.ps1": "ac6f1b6f3607b87260ade33fe3914fa4f17bc97eedddaf11dd38949445e96d6a",
    "scripts/m1-python-win64.txt": "6cdb7826912047ded777d085f73e0f189b4f566d2c880e634de83cbf9f26180d",
    "scripts/portable.py": "42d39726b80f8f94ee1e8f405e3b025e5fa42d09df58c3346a59c308cb003c51",
    "scripts/setup.ps1": "2fbab16f218ac7b2136cb828f4eb592dc51b1019728122251aedc360c0fc6ec1",
    "scripts/verify.ps1": "d6f8627cf8590cd123c2f3e50d8f09a30c019aff21b4c6f8d07176a054738484"
}


DOMAIN_SOURCES = {
    "core/problem/definedness.py": "62c3de994eabc1b338ba49e7656227626918a073e347dba512f1a3739b5fefad",
    "tests/test_definedness.py": "36409a6697df574495c5c81efc46ac399e8fec34ff65b2a8a478a6bd0401f04c"
}
DOMAIN_EDITS = {
    "frontends/task.py": (
        "06fe1fedd0012787ee01daf31f453839a3626b3976f4e8acccd7515f5606e7a7",
        "29bd5a359d4c67394fd31bf30687d99cf5b7dd4745ab6e1c9a713b141ad5e1cb",
    )
}


VECTOR_DOMAIN_EDITS = {
    "formal/ORProof/VectorTask.lean": [
        "19ac6b031b65a2406421dcecfd4e06cbc0c85b53ae47e59d5b1715695bcf5edc",
        "147192eefebbc24f5cabec211d9bfd0e977a6d7b1d512b07c2d3e207e95cfda3"
    ],
    "formal/isolated.py": [
        "ae8d228aa306513037baf2c0f6dc7364678101782c59f2deea0d4a4ef7df871a",
        "848be81cee3cef44b3eca64564d5eae0b3f5e3c88d0e3d415917506837adf44e"
    ],
    "formal/vector_task.py": [
        "5084dc5e7464d6d95f7c68bdfaf7a90cfdf242677d2106dd2e114f3038e39e81",
        "6cf06dcf10960fc6b51546987bcf06591ca9732d6daa28e100e8e2606f8ff4df"
    ],
    "tests/test_audit.py": [
        "11289fe8dfc443ed79698872aa35afbd36885500a55778707849a74845124667",
        "f1c72fb5b56539f683ecf2991945ad821598f5cfe157f1e9c4c5ce04e90423b8"
    ],
    "tests/test_revision.py": [
        "a53bd13a79e5bc458c1f8f982fd15c614d89abc7d096ceb300a552390614ab17",
        "40b0e300159e8e353380e972c4f0df70d1194af62071322e5a70015446ee9e58"
    ]
}


ORDER_SOURCES = {
    "checks/vector_order.py": "021b68b631f5cf3ffc0f51bb277de2ce957ca83e41982e8f1d1684e4e65c5faa",
    "formal/bridge/VectorOrder.lean": "e132538dc0dea0f084263f0ba1585cec967fd372aee50fcf30a802e8e7a48aa8",
    "tests/mathlib_order.py": "3aebc1a4daa584ab2fe57e3afc0d56ba200b30a6bf3bf5524f3da15260dcff05",
    "tests/test_vector_order.py": "af933ac31a69e671c3af0530efe55ffb269a70442953b1ff396a46ee2b17a657"
}


COST_SOURCES = {
    "checks/task_cost.py": "402328aeca404c9b818b4a771c8ffc239e57003a431facc8dd5d0b2dc016e424",
    "tests/test_task_cost.py": "5b5467be95045d81a941c2380f316eb0d6b28b24ecfa41fb9ffa88cc3bc414ab"
}


SINGLE_OPEN_SOURCES = {
    "tests/test_single_open.py": "db3b46047b562cfb8f84012df458a121584be1f96ffafb8435648f96ae9919e0"
}
SINGLE_OPEN_EDITS = {
    "core/synthesis/rounds.py": [
        "b9e1d17313ec938efdd32cf27d3a697e52400fdee57161484b3970dfd4ef1854",
        "2537f9f816ba7be44f0a69541e108a359d56fd27eab1616a251efe0d2cd3def5"
    ],
    "frontends/select.py": [
        "2dab89b97f96b6388e4fbf70ab396968f385ff82abeb3772042e646d7472ecc8",
        "a182e3f24211ccb6c9b73212aecb2e1648d47ec1c1310b4e1cdb7ac68d184459"
    ]
}


REACH_SOURCES = {
    "formal/ORProof/Reachability.lean": "75430e9be1c1fb3652f85d220ae9a40d862910b2869720f3cd6a5e54c3c2458c",
    "tests/test_reachability.py": "2cbc07a62a8930804341a80c64fb4776579df63126516c338bf4a4e369154b69"
}
REACH_EDITS = {
    "checks/vector_order.py": [
        "021b68b631f5cf3ffc0f51bb277de2ce957ca83e41982e8f1d1684e4e65c5faa",
        "176d05c6d2b46d21946bd2ac230717296d32ae6f057867427e33352899018cc0"
    ],
    "tests/mathlib_order.py": [
        "3aebc1a4daa584ab2fe57e3afc0d56ba200b30a6bf3bf5524f3da15260dcff05",
        "43887f02bfec315ab67a2e9c734d5ac13c327f1ddf69a71587fd0cf1e24ff762"
    ],
    "tests/test_vector_order.py": [
        "af933ac31a69e671c3af0530efe55ffb269a70442953b1ff396a46ee2b17a657",
        "fadd2660f54db91b9d84fb369e6cfa6bc768cb762563381038203bb34336eed3"
    ]
}


FINITE_SOURCES = {
    "checks/finite_semantics.py": "30c3c5b1797f07f64637370c0dd37bfe199a241aa96f40e96cce7d39c9cf48e5",
    "core/finite.py": "478390e12b03c05695b9b88130b493d9d93e9159e4daf19bceff534409c16b0c",
    "examples/finite/selection-data.json": "3b63598155828d68ca50cfe213d58557d6c38c4c37b5e2028c57f6f98e8cea1b",
    "examples/finite/selection.json": "a0e4f26bc50b57031b9d4d479ba125a7296c7253c12c62e34638d1d7d1137e4d",
    "formal/ORProof/Finite.lean": "614044920195c1d1a306f29b19ccabe29ca40909b5832d890e2d154345605886",
    "frontends/finite.py": "19502ee3a30fefd33cef2b001e44e64365e75b4091b9c873045b04423f3c66a4",
    "tests/test_finite.py": "0a465eee643683da5fecc4cd47b5b184ca6352f863c101a41b925edb47c9c111"
}


MEASUREMENT_SOURCES = {
    "core/measurements.py": "82ac3ecbbcfa051cc82beae30bf0ba6ada289dd50173f950c460edb53d1c4474",
    "examples/production/capacities.json": "f85b9535027190b74450777a9d48aa5d692565e774230bd921b717fbda279659",
    "frontends/capacity.py": "ab9a8c6233a8e68b385e3a10957a790508862615f22c07ef93e85d19c031fc1a",
    "tests/test_measurements.py": "ea0f2eac394fbb7f74539bd64e99d3fac8b7875f60a16b412ef05da5d3ed3ce4"
}


PLATFORM_SOURCES = {
    "checks/branch_platform.py": "e016d799ae9a88c8877f376621f26081790ee6485cbe3e76085a3188821ee49d",
    "tests/test_branch_platform.py": "ce531d5d4454473d8296fa059c708a4fe825e7b6d56cd6718c2a6ea3e6fc9cec"
}


COST_REVIEW_SOURCES = {
    "checks/cost_review.py": "ee93bcc7b10d8d363176986c566b4f79cfe1275c11e369641714d5fc408f70a8",
    "tests/test_cost_review.py": "af88986ad7165176687bd7be238cddc59bd3a75a8648ea438ad6a2f0222ad64a"
}


UNIT_ORDER_EDITS = {
    "formal/vector_task.py": [
        "6cf06dcf10960fc6b51546987bcf06591ca9732d6daa28e100e8e2606f8ff4df",
        "30c1bfd8a84971307f19c84e4818a0bb931be92c13f405299fc40372fcc39db1"
    ],
    "tests/test_dimensions.py": [
        "85171de43f8ef7c94122034593d052d2b4c0a2b262cd37bae6c5b5ded5a506f7",
        "5a5283a31c18cc70e00a31416742f741b4392bd888253c503a07e92512409aa9"
    ]
}


WITHDRAWAL_SOURCES = {
    "tests/test_lemma_withdrawal.py": "ad21cf6c53ef8f9d70556b3bc87608997878c54ce31280f93bfe1888fb89348e"
}
WITHDRAWAL_EDITS = {
    "formal/revision.py": [
        "8e9d11c00f13e248812c596d913e8399b239b60b7c57fb42049a60d100264cea",
        "c8ed452848c55795bec1b47d7e44f6fc16fbab78fbf556fc0c2914b0bb1db29b"
    ],
    "frontends/task.py": [
        "29bd5a359d4c67394fd31bf30687d99cf5b7dd4745ab6e1c9a713b141ad5e1cb",
        "356f3a277a4f92c35a5e9b9ae071e61eccf5bafebda9a44891e7d61bf16096c0"
    ]
}


PAIRED_SOURCES = {
    "core/synthesis/paired.py": "1431bb3d82c9c4466c9548cc9d24cb541089fc4562c0ce3c32b1bfce6c129526",
    "examples/synthesis/paired-inputs.json": "ca4e241cbb714d4f33407f8fb2dc3e443ad06f86ca8311da4e5e6d17a44dc784",
    "examples/synthesis/paired-panel.json": "4c920dc2d7a14addd21259bd69d90c1ca26fde19a2599ab213cb86cd1b93a182",
    "examples/synthesis/paired-policy.json": "f028b503c06de3c39a36c9c915f57d92bdeb017a9bd3ed6a4df88be78b77611f",
    "frontends/paired.py": "d8f18c0e3d8332c0351bef37dde359164a793fe7f1fbcea6b14cbf6ee092c813",
    "tests/test_paired.py": "d949172814bd9843650d9bf2ce71b3ca38cefbd2681825462804a89e598d079e"
}


DYNAMIC_SOURCES = {
    "examples/finite/assignment-data.json": "536aa63b16186c393fe276194874cb02890582a2a13a20682510cfc9c503fb65",
    "examples/finite/assignment.json": "0ee9c525ddb053b8112a728b5fc58bc2289d322afe3c088ff4f27a4784923aa4",
    "tests/test_dynamic_keys.py": "498f979408b9a810f2f7dc87042a2867053897fa8cbaed3d8ae90729ba182217"
}
DYNAMIC_EDITS = {
    "checks/finite_semantics.py": [
        "30c3c5b1797f07f64637370c0dd37bfe199a241aa96f40e96cce7d39c9cf48e5",
        "9e6257fb2c7fcbc6c377c5900df0287c58f57f557b9f276a0d8df4ce574ee4aa"
    ],
    "core/finite.py": [
        "478390e12b03c05695b9b88130b493d9d93e9159e4daf19bceff534409c16b0c",
        "f69cab369d7d79531b90e34188c7f4762c5f33551eb60be067a8bb85f2797d09"
    ],
    "formal/ORProof/Finite.lean": [
        "614044920195c1d1a306f29b19ccabe29ca40909b5832d890e2d154345605886",
        "f39ee812e38ec30064efb7f3d18b250bf54f0015f9503e2bb042428b1602188f"
    ]
}


SOURCE_ORDER_SOURCES = {
    "checks/source_order.py": "25762156da7e058f979c41fa530840d2c76dbc21d9bb9c1bd14ac4fe64aa8a89",
    "tests/test_source_order.py": "d494bc6916b287b2b691d1ef747aff7a92483530a157b4c366662056c4756c98"
}
SOURCE_ORDER_EDITS = {
    "checks/vector_order.py": [
        "176d05c6d2b46d21946bd2ac230717296d32ae6f057867427e33352899018cc0",
        "0864200550a5ef4543f8f9123fc22144c96dd8627de9f89d625c5eae4b49978a"
    ]
}


INTENT_SOURCES = {
    "core/intent.py": "ce3eeffb5d21b630fbd9ed0d3a07aa3a4a3f05badbf0aa4b4472fca91ac8ee9f",
    "examples/production/late-review.json": "9b62c33f9c40581c4b47d68fb8b768cc39b24bfb23d6f4abd84c29bc825040c6",
    "frontends/intent_review.py": "42be1ed5c94be462e511d73ad032ff231331b4f5a30d8ac58a50f263b885e00a",
    "tests/test_intent.py": "ee9f3fcf8611d43408093ac9fbfe48bd080d8edc02363db4db47793e9829cc96"
}


REPAIR_SOURCES = {
    "formal/ORProof/Repair.lean": "aa1978551791a5dcf84a451a30c3d4c1e798ad48d9725ef62f08939052b040c2",
    "formal/repair.py": "27516cafc7049028767f2483e793036174f835c03a4c404922864811a4d7deb3",
    "frontends/capacity_repair.py": "db5de40fffaed994be42ead87f8aa3e85e999bb3639ce67cf2ec5c70aa6ea115",
    "library/flow_priority.py": "7b0fe65f073c0a25cb7c73318a723ecfe8f83bcc2a768d6f53c67c0da949531b",
    "tests/test_capacity_repair.py": "25cafc3c1614a3b02a4672ed68fc8b561ce52bbacad7b4e96573c2cb94627f95"
}


EXTENSION_SOURCES = {
    "checks/extension.py": "780c7706b35cef56898aae62ec03382675b1ef016fbadbef4232f6f8d3c220c9",
    "tests/test_extension.py": "fafab379599464b928b721638db195d2f48f4424f0da0834d7f67621790eba19"
}


NAMED_SOURCES = {
    "formal/ORProof/Named.lean": "85eb19237ab66229f6fabc9031bf3948acd670fdc816c1f36e9b51f7002c4bbb",
    "formal/named.py": "d4b6cfbe5fa514e950473a057654c70b367afabce2522fc457507528c5c656a3",
    "tests/test_named.py": "7c5d006fae3eda6697d8b4e774e77b51fa944f245b33c370d9e02b513c97c8da"
}
NAMED_EDITS = {
    "checks/vector_order.py": [
        "0864200550a5ef4543f8f9123fc22144c96dd8627de9f89d625c5eae4b49978a",
        "7791e4f18c18f846ff11b45342704a49eb59dcae7bf2dc4d038f7e4bd97ff7e5"
    ],
    "tests/test_vector_order.py": [
        "fadd2660f54db91b9d84fb369e6cfa6bc768cb762563381038203bb34336eed3",
        "3a0989347cfd6f1ed97c7324c98636dd7bdad576215a650d0a88c6ee69c47d20"
    ]
}


MATHLIB_TEST_EDITS = {
    "tests/mathlib_order.py": [
        "43887f02bfec315ab67a2e9c734d5ac13c327f1ddf69a71587fd0cf1e24ff762",
        "220f77264f265644de6e1e7ab5d82913f3f54dbe30fef958d32988767ca1ae65"
    ]
}


LIVE_GRANT_SOURCES = {
    "tests/shared_storage.py": "51f95aff515e6e91fe63e8ff996dfa61e82e06736135380a3946d2c10630538e",
    "tests/test_live_grant.py": "47bc8ef87f93a5128d1d27b1f5e6faf8ced1a4ed8376133848adbfb5a63f1e4c"
}
LIVE_GRANT_EDITS = {
    "core/admission.py": [
        "1fc2a5287c82ae65ed51a734ef9a2e5537190867c340f4648bf63b691e815116",
        "398230fe562578f6a1623bf892f780ea50d68858df8d75f57f7c69b760be32ea"
    ],
    "frontends/guarded.py": [
        "1c3fa2fc30f0a8743fabdec47de6a4e3eec90ab7fb656198b5e7626d11b5ea05",
        "fbf22573ca1cc5b30252c56a9705662ef88dd5c93cf8b79700e6b9254f457a34"
    ]
}


GATE_REPAIR_EDITS = {
    "tests/test_backend_gate.py": [
        "07ba9032438e2fc1397eff2792c0a8185b53da52897bbcb7fe751e89f349d260",
        "20d2701b0b0de4e257c15baae1bfd036cefa853701e2453837347aa34bb2e689"
    ]
}


REVISION_ARCHIVE_SOURCES = {
    "checks/revision_archive.py": "b0cac2bc4b9b0c325a572f5d5e1ca2d11070cd9b92e7774ceeae2b40648df183",
    "tests/test_revision_archive.py": "676a8d0561d6848e52efc2248501132cabb4eaad58a8111d7a4c02e297c80c65"
}
REVISION_ARCHIVE_EDITS = {
    "checks/cost_review.py": [
        "ee93bcc7b10d8d363176986c566b4f79cfe1275c11e369641714d5fc408f70a8",
        "ce9c2ec8a30b018360320bed799d6f0dfed1135974587661e7e18289777c035b"
    ],
    "frontends/task.py": [
        "356f3a277a4f92c35a5e9b9ae071e61eccf5bafebda9a44891e7d61bf16096c0",
        "7e6a5dfd7287b6f03091bb2c36ddc970704b493951789485031bed957086b614"
    ]
}


BOX_EXCHANGE_SOURCES = {
    "core/backends/exchange.py": "13917bf3025a5050d3882270a59913204326e570582787b54449cabed4d78d62",
    "examples/portfolio/boxes.json": "1e7773608dac97efa1532b7b7b0afa0d80ce4752b3adfa063ddbc1f1389f9edc",
    "formal/ORProof/Portfolio.lean": "2a5a48aee7a12cef9e3cdf1bc817b36d6633a312a6fddd3e3b726489a8711200",
    "frontends/exchange.py": "167c386a0fad230bfd81f6eb763443b2b46b6c9a6b76e775ff7590487cef4095",
    "tests/test_box_exchange.py": "41aebc1e7245aca90b6a62087bc0d767d4ed8b0f98dc8a0b63c6e5feb8827355"
}
BOX_EXCHANGE_EDITS = {
    "core/backends/portfolio.py": [
        "e794f1933b21c545c1064fc9aeab9ba5422273f3d936d15639f4a022845d33f2",
        "ffe3a6163d92c41686adf75879e8c547e46c4b936cd0f4cca7babab9562ce68d"
    ]
}


JSP_PLATFORM_SOURCES = {
    "checks/jsp_platform.py": "7a3482cf24ccc53e87e8fc33ae41d31b4f6913d6b76be7c5be035e8acf0a4cd8",
    "checks/run_correspondence.py": "4d5aaf92100dd959d122db29f18b4988dc90d67ed0ecacaaef6a2c9d5e836b19",
    "tests/test_run_correspondence.py": "500899224146507dadb55d96cb2a3b2102f646ea30867e054fff3c3526d9d535"
}


CONFLICT_SOURCES = {
    "core/conflict.py": "d23821f589b254b079ab4d1300836cf2fabad9788708a0ba0ef008d9ff4a8620",
    "formal/ORProof/Conflict.lean": "d0c942d4e32690563c8fc5d41482540ec8099a0e330d0ba2f47e23651b0d0662",
    "tests/test_conflict.py": "1b88f28dbae3f98213ed6f66f00ca0212f9396342026c1a8d0df878dad09f544"
}
CONFLICT_EDITS = {
    "formal/semantics.py": [
        "701cdf6c93ad1beb33cde874b17e431fedd6daa7c3f06de6e5730d68dadcec57",
        "9c0104d4716899fd9cc5ae5c686948991a807930d3afcad16dbc142656717094"
    ],
    "frontends/semantics.py": [
        "62fe0bec24e5bb20b6f4096ec150c47a18e0a31bef54781e66ea3912425d0f82",
        "9740da6bed24b82852b05dddcbe4d45dec70db54a242b2e5f36e6800408850cf"
    ]
}


TRANSITION_SOURCES = {
    "core/transition.py": "e584ff0296be090dba212b3edd245a71fe9e46fee37920357bfc6f8d9f2f9074",
    "formal/ORProof/Transition.lean": "8eb6fdea950f8768e08bb9bb243d284ffb082b449053fec22fe64b9ee2234ce7",
    "formal/transition.py": "0c70e33212db2619f695cd86093d4313cd88d561d408a319f4fe78789881d23a",
    "tests/test_transition.py": "84682af3e94da27e25572c2dfe54b7dadb59672e4aa436d2201f1052161ab974"
}
TRANSITION_EDITS = {
    "formal/semantics.py": [
        "9c0104d4716899fd9cc5ae5c686948991a807930d3afcad16dbc142656717094",
        "74c09bd92a4fd06ff55a9d2fa1bf9a2bc1e17f6488992819759c605590a4232d"
    ],
    "frontends/semantics.py": [
        "9740da6bed24b82852b05dddcbe4d45dec70db54a242b2e5f36e6800408850cf",
        "dff4906d6ec9a2bf1480ab036e0592cfbfb91283017bf0ff488f7911ff053896"
    ]
}


FIXED_EVENTS_SOURCES = {
    "core/fixed_events.py": "e5d546703aa8c40779ccfa83bcb40816d7333e46e457e1b2f5bf53be2985d0d8",
    "examples/semantics/production-events.json": "f17815ae0a73cc9e8175b12581d2b22fc4b0dc57a29016bd9c0e0d442860e374",
    "frontends/fixed_events.py": "684eb5077bc1f680826328a4da7665805da28b2420fd4ac0d157a291e1f0e200",
    "tests/test_fixed_events.py": "745882970cf6157ceca5cad70a67cdbc78ca8816f9f14731dd64bebe91cc5676"
}


DELIVERY_LINK_SOURCES = {
    "core/delivery_link.py": "f8dd240e1ee7b9ba573a7b0f94517944a615b8ad5de7b04370aefa9d3b25e296",
    "examples/production/periods-bc-review.json": "1a7b6f80c710aa66833ed6915f85273231ade8ce7e025228c28b9e83393352ef",
    "examples/production/periods-bc-submission.json": "a3fce9114ea7a853a1c932bd6749ca7d30936f259c6c238a680da88a6ade8ee9",
    "frontends/delivery_review.py": "a7a089e4b279a0d267ae4b31740310cd67a0c158fc428f959529842d5aaede4d",
    "tests/test_delivery_link.py": "6c757006d5c25be32f2e8af2110b15a28fca7767499e37c95c23c196f96dc20a"
}
DELIVERY_LINK_EDITS = {
    "core/intent.py": [
        "ce3eeffb5d21b630fbd9ed0d3a07aa3a4a3f05badbf0aa4b4472fca91ac8ee9f",
        "9ac056a272e4fc931914431b74cfd497edcaa3e819f03c52b3c774cb6d0d3997"
    ]
}


KEYED_SOURCES = {
    "checks/keyed.py": "fe7285dcaaeca5c5816511faa50f37e689df4664b24772d40a1741e877a61658",
    "formal/ORProof/Keyed.lean": "bafb9ebba175d37358f89ef81168b8205df2459bff7821ee54d5911026ed0d9f",
    "formal/keyed.py": "c6e38c3699b9e299d346cfd1b4b0cd5d24dae1b500a009b164065d80b3de2a00",
    "tests/test_keyed.py": "d81a554a2e5c284358317364a8eda25c9e6c0d793c1b7117b1aef5be44881564"
}
KEYED_EDITS = {
    "tests/test_backend_gate.py": [
        "20d2701b0b0de4e257c15baae1bfd036cefa853701e2453837347aa34bb2e689",
        "0152d3130cd7aa7cc2d5c0e803b31fd4cf42e2533043319303ddbb0817936bd8"
    ]
}


METERED_SOURCES = {
    "core/synthesis/metered.py": "0c4daf47668db660323bb61fb6ea26e9446d8a4241002de915e769f91b013d8a",
    "tests/test_metered.py": "2a980e597feb853a19eb9bbe46f4d684bd7ea1450de683aef97434c6938dcaf5"
}
METERED_EDITS = {
    "frontends/paired.py": [
        "d8f18c0e3d8332c0351bef37dde359164a793fe7f1fbcea6b14cbf6ee092c813",
        "6fba32d7844901b717b5a01edecad9def5b1e11eb83c6baad94fc62b2540e466"
    ]
}


EXCHANGE_LIMITS_SOURCES = {
    "examples/portfolio/boxes-limited.json": "06d0ef8902a1527b78ad69ad67dec9c475b1124caeafdd65978959fef0c8ee14",
    "tests/test_exchange_limits.py": "b0fd2396afe5c9f6cc332ea557198386e01061bfc35a962bebc6529cddd4891a"
}
EXCHANGE_LIMITS_EDITS = {
    "core/backends/exchange.py": [
        "13917bf3025a5050d3882270a59913204326e570582787b54449cabed4d78d62",
        "06e19c8ba506c111aafe708c6252b11b0c2a048f0faaae4eee3d87ac650afaa5"
    ],
    "frontends/exchange.py": [
        "167c386a0fad230bfd81f6eb763443b2b46b6c9a6b76e775ff7590487cef4095",
        "71960aa4fe12d1cf4d4cc049c5d5612e5ae76cd287ddcbc20ed317bbc640e9f4"
    ]
}


COST_SCANS_SOURCES = {
    "tests/test_cost_scans.py": "99e52cd166693c3373272ef237915627cdc85bea96c81b1cc5097479cd60db71"
}
COST_SCANS_EDITS = {
    "checks/cost_review.py": [
        "ce9c2ec8a30b018360320bed799d6f0dfed1135974587661e7e18289777c035b",
        "1bfbd1659e7ed59e451fd6f0c7c8705040ae26c96384cb3c9800d736a78c43b0"
    ],
    "checks/revision_archive.py": [
        "b0cac2bc4b9b0c325a572f5d5e1ca2d11070cd9b92e7774ceeae2b40648df183",
        "b56bb74fb865badeb8ece55c0e762edff008707c0b72e6a112491e5072d2e90a"
    ],
    "checks/task_cost.py": [
        "402328aeca404c9b818b4a771c8ffc239e57003a431facc8dd5d0b2dc016e424",
        "2063a1d7dbdcef11a7d108babe336dd430603e60b98b711d52495ff3498f29f3"
    ]
}


EXPECTED_SOURCES = {
    "formal/ORProof/Expected.lean": "fd638392667bbd56ea6c7b50614fbb8a87f63b5d21290996d7251a11b2037079",
    "formal/expected.py": "091607328d5231f34dfad190e0faeb09a63f18b88c95dd86fdcadfa48242a5aa",
    "tests/test_expected.py": "0cae3dcd0b2e7acef05e2fc944a920833bce541e64a95c6751bb859a2e8c86fc"
}
EXPECTED_EDITS = {
    "formal/keyed.py": [
        "c6e38c3699b9e299d346cfd1b4b0cd5d24dae1b500a009b164065d80b3de2a00",
        "f28809bcce42da0f9eeb6071c3c987b36beef578cfa8dd632487ab11696cc2c7"
    ],
    "formal/semantics.py": [
        "74c09bd92a4fd06ff55a9d2fa1bf9a2bc1e17f6488992819759c605590a4232d",
        "d5e2509e65b9cc4af72bcc6a486b7cfc5138925092b3885c3455782106c0f9c2"
    ],
    "tests/test_keyed.py": [
        "d81a554a2e5c284358317364a8eda25c9e6c0d793c1b7117b1aef5be44881564",
        "8fe1dbbac3155f7e35e27eff555357f765e7fed17a3319dd21e6085a91c09037"
    ]
}


OUTPUT_CLAIMS_SOURCES = {
    "formal/output_claims.py": "2cfbe18683752ab5138b815bfffe79be13ce75f37094d29ac96cc3dc4f48e6c3",
    "tests/test_output_claims.py": "99e86b833a0feba71ef80d644b5cd1e07fe4e7d6674f70d51eed5c64d039aed3"
}
OUTPUT_CLAIMS_EDITS = {
    "formal/delivery.py": [
        "fc53df3f799f5a8b5982259a4c077fc639a0788f0383dea8475dcbc963454c7e",
        "4c854815f0e3344414da51e82537516aad16eca4ce75ea6d2270cb6f10dd14d9"
    ],
    "formal/repair.py": [
        "27516cafc7049028767f2483e793036174f835c03a4c404922864811a4d7deb3",
        "182e6f90d6417c671b028f498679cfa8e526f41f513b90718c30378664e6414f"
    ],
    "tests/test_fixed_binding.py": [
        "91afab849e639ef16573f81d1b0516df8cb40aa8d88828c6dd107228e9d235d7",
        "3634b4b749382924200eb2254bdcf2b10508ae118dc0e5b7ba7a338bec621530"
    ]
}


DELIVERY_ARCHIVE_SOURCES = {
    "checks/delivery_archive.py": "386a1443c0745c2c25c3397595c53d20531615ffc0dd4095cd9e7372e2358a04",
    "tests/test_delivery_archive.py": "4a65b98cb7910d9d0d8b47f0c25eb855fd4ccd061f8d3d8e698a0e6cad76ff56"
}
DELIVERY_ARCHIVE_EDITS = {
    "frontends/delivery_review.py": [
        "a7a089e4b279a0d267ae4b31740310cd67a0c158fc428f959529842d5aaede4d",
        "c11fd01f0497d5c1cc34c02e162f754b01c4e54035f397e2fbe870f512ecac4a"
    ],
    "frontends/intent_review.py": [
        "42be1ed5c94be462e511d73ad032ff231331b4f5a30d8ac58a50f263b885e00a",
        "4fe1035a44acf8d8f16b18302e1665e2cc8f2c97ad7893a551e3df337e132749"
    ],
    "frontends/task.py": [
        "7e6a5dfd7287b6f03091bb2c36ddc970704b493951789485031bed957086b614",
        "c8104f98eeba20608c255e70ef2aaa500067d9c883e4452b7191057205d3e581"
    ]
}


DELIVERY_JSON_EDITS = {
    "checks/delivery_archive.py": [
        "386a1443c0745c2c25c3397595c53d20531615ffc0dd4095cd9e7372e2358a04",
        "06dec37c40ca621c51d415efc646d0f492c29bff19c6fdca8d483abbd0b8b2a6"
    ]
}


CONTACTS_SOURCES = {
    "core/synthesis/contacts.py": "6b3bbd8bb73edb7bb391e91ebecb8c35926a346714171e3d172ebcdd82db5a8b",
    "frontends/contact_panel.py": "2341394f725e70c682333b0a8ac004b22545771175478f127afeb4cb4724278c",
    "tests/test_contacts.py": "53b6a2a851423f4efc01311549702394ea800e600733b5e7c6f7d4dfe900fe74"
}
CONTACTS_EDITS = {
    "frontends/paired.py": [
        "6fba32d7844901b717b5a01edecad9def5b1e11eb83c6baad94fc62b2540e466",
        "923ecf061a1a7a03d8a8dd0e4b4af5ed749905b102cc1fe72c966027417fe5ac"
    ]
}


KEY_VISITS_SOURCES = {
    "formal/ORProof/KeyedVisits.lean": "d4d9ccb132bee98eb6acfc9cef1294a4a753dcc3a1380562cc0e0f4828cd5d54"
}
KEY_VISITS_EDITS = {
    "formal/ORProof/Keyed.lean": [
        "bafb9ebba175d37358f89ef81168b8205df2459bff7821ee54d5911026ed0d9f",
        "df7c6a160fd83d01cc444a1be24c26ded4767b5ddb27dcf65e016f4ad06151c3"
    ],
    "formal/expected.py": [
        "091607328d5231f34dfad190e0faeb09a63f18b88c95dd86fdcadfa48242a5aa",
        "0fe4d151ddd31efcccdcd0f5b848b13dbef25ca947d87e2fdaadc5d46ee5c31a"
    ],
    "formal/keyed.py": [
        "f28809bcce42da0f9eeb6071c3c987b36beef578cfa8dd632487ab11696cc2c7",
        "8b5e3c7bd41e3094b5334c4e47311a86708820d163342e45eed889e61cbc3397"
    ],
    "tests/test_keyed.py": [
        "8fe1dbbac3155f7e35e27eff555357f765e7fed17a3319dd21e6085a91c09037",
        "c68d10339013f9bb5cac2868947f1e22f223f36137ea6fe5f7fb604cfe0e1be5"
    ]
}


REPLAY_DIFF_SOURCES = {
    "core/replay_diff.py": "57860f8e96222452345c959b7ae55ef9c2603d6dd9cd770ede5b46c8ada31249",
    "tests/test_replay_diff.py": "cabac4e6b691ed18e90d976bb9cab99c7a360c99131c263e5df3735afbd8bd44"
}
REPLAY_DIFF_EDITS = {
    "frontends/task.py": [
        "c8104f98eeba20608c255e70ef2aaa500067d9c883e4452b7191057205d3e581",
        "706f3fccc4e444a01986244bc6dc1aeb4ccb71cbf453d8497293f78f1be92f05"
    ]
}


TRANSLATION_FIELDS_SOURCES = {
    "tests/test_translation_fields.py": "bc6222562e827eebe304de73ce6c9594f5e740f61ff797bd97ff2dc10cac475d"
}
TRANSLATION_FIELDS_EDITS = {
    "core/replay_diff.py": [
        "57860f8e96222452345c959b7ae55ef9c2603d6dd9cd770ede5b46c8ada31249",
        "527afb3554b937a52ec42f3684dedc0a1ac4e324c7937912659dee1c12446c62"
    ],
    "core/semantics.py": [
        "df82217195b368803a4a382f0782cb4ff931e6ae7fb466877878fb630204145e",
        "1685cb18aea4cb3ac17849121521668858aba067fd916489e0cec77fa5785bc3"
    ],
    "frontends/semantics.py": [
        "dff4906d6ec9a2bf1480ab036e0592cfbfb91283017bf0ff488f7911ff053896",
        "8d6e3153bf21f534614db22189fce1973894c280787176698ccadce81a66822a"
    ],
    "frontends/task.py": [
        "706f3fccc4e444a01986244bc6dc1aeb4ccb71cbf453d8497293f78f1be92f05",
        "44bac75ef8027d815f0d7bc47261c82bf81d182768266b55d47b6b25dfb0c804"
    ]
}


VECTOR_CLAIMS_SOURCES = {
    "formal/vector_claims.py": "1f683029fa5e65f219067d9acb2f5dbfb46a29b19d9cafbd517fdbb60099084b",
    "tests/test_vector_claims.py": "4cc993b37c5fa1fdb5f39a85513f8cfd69e65cea811b81ceb8fd25bac0887c54"
}
VECTOR_CLAIMS_EDITS = {
    "checks/source_order.py": [
        "25762156da7e058f979c41fa530840d2c76dbc21d9bb9c1bd14ac4fe64aa8a89",
        "4979a949b46788e91be28fb3a0396c2399704c47dc0c1dc96ecffcb3b1a48ae8"
    ],
    "checks/vector_order.py": [
        "7791e4f18c18f846ff11b45342704a49eb59dcae7bf2dc4d038f7e4bd97ff7e5",
        "5b6f7d862d95de69d3366af6a9902466e14b0a82728ef8eab79bbe32496bd75c"
    ],
    "formal/ORProof/VectorTask.lean": [
        "147192eefebbc24f5cabec211d9bfd0e977a6d7b1d512b07c2d3e207e95cfda3",
        "df578e17c5036ad4e513d0a52e6b2d0bd8721add4f9dcb66000c9d845bfef463"
    ],
    "formal/isolated.py": [
        "848be81cee3cef44b3eca64564d5eae0b3f5e3c88d0e3d415917506837adf44e",
        "c63957ccf565734c60cac8ab91ab5c48f3ed42906b026fd1a93e714f1382f24d"
    ],
    "formal/revision.py": [
        "c8ed452848c55795bec1b47d7e44f6fc16fbab78fbf556fc0c2914b0bb1db29b",
        "152e6eb56fe33831616247734edb0510a027aadc4c9c511ab8acfe6b63bd5502"
    ],
    "formal/vector_task.py": [
        "30c1bfd8a84971307f19c84e4818a0bb931be92c13f405299fc40372fcc39db1",
        "dfedf3c6f8938d936bcdd78a9d3f43420a1e1aa3fdddd20546ff9b8b91441411"
    ],
    "tests/test_vector_order.py": [
        "3a0989347cfd6f1ed97c7324c98636dd7bdad576215a650d0a88c6ee69c47d20",
        "05b1de392467bdb8eac11bd6d11b680028da7fd8396dd31cc010039b866c7021"
    ]
}


SCALE_REGISTRATION_SOURCES = {
    "frontends/scale_review.py": "f612f6124f74b2887e8453aa9bc834b0fc2a2cd3eeb4c087f8253ecc4ef0a01e",
    "library/allocation/registration.py": "ee5ad3fc0f88579c91b96a3b586c90585cbb89136843da3b9e49f8f27a66171a",
    "tests/test_registered_scale.py": "9b5c117daec6e0a6c90eede55a46991a2b0e1fe1278608ed73877454d19e2f51"
}
SCALE_REGISTRATION_EDITS = {
    "library/allocation/replication.py": [
        "e93b618edea1cc4dc2dad7f8481c271b80645bdba8fcd37bfdf96923d26820d2",
        "469bf76b4a04a7b82429e13f6a5b008580e7ca2a466cbb929b707f171eff61ff"
    ]
}


KEYED_DOMAIN_SOURCES = {
    "formal/ORProof/KeyedDomain.lean": "4615e3cfb752ccb98d74e5a53428d89400a4d96ed2b0d523bd8156e799d746d5",
    "tests/KeyedDomain.lean": "b651e6e53df9845b443cc685a115d960dce38038cdc1d59a6f9b2dded13ef6df"
}
KEYED_DOMAIN_EDITS = {
    "formal/ORProof/Keyed.lean": [
        "df7c6a160fd83d01cc444a1be24c26ded4767b5ddb27dcf65e016f4ad06151c3",
        "5a7c6fb2e7a1974177a4aa44ce6a23c319a87566afdd423235e2694302f98d40"
    ],
    "formal/ORProof/KeyedVisits.lean": [
        "d4d9ccb132bee98eb6acfc9cef1294a4a753dcc3a1380562cc0e0f4828cd5d54",
        "34ec95978d4a01a4ffbd0c88c4ad2a03f7612371f7de018d8d4a079b799a912b"
    ],
    "formal/expected.py": [
        "0fe4d151ddd31efcccdcd0f5b848b13dbef25ca947d87e2fdaadc5d46ee5c31a",
        "577a161f5afff60164c3b95d0918cf2ea5015403b1c801afae0b3316c67702dd"
    ],
    "formal/keyed.py": [
        "8b5e3c7bd41e3094b5334c4e47311a86708820d163342e45eed889e61cbc3397",
        "50ea0e06ed13dab26c95a367bff7411deec4ff535aef4585f2e311e21b581b11"
    ],
    "tests/test_keyed.py": [
        "c68d10339013f9bb5cac2868947f1e22f223f36137ea6fe5f7fb604cfe0e1be5",
        "4f052f9a111824093cc01cf47a569df8862e8872acbbe038d025763b4fb8447d"
    ]
}


KEYED_RATIONAL_SOURCES = {
    "examples/finite/blend-data.json": "07224eeb9719f994b9d033b221bebe7f317983ed7c2db077356c287006270b62",
    "examples/finite/blend.json": "cb2593ebaf83c881dbf9671f1afcb23ade1f862706a8fa0049dcdd3eadebd7a9",
    "tests/test_keyed_rational.py": "a564ba512d092ead44153f24388b991eeaffbb415d5c3d422359d02ebdb67256"
}
KEYED_RATIONAL_EDITS = {
    "checks/keyed.py": [
        "fe7285dcaaeca5c5816511faa50f37e689df4664b24772d40a1741e877a61658",
        "120388ae533b73886244a95bbab95bd02259e54da2f0a6f771a8ac537973724a"
    ],
    "formal/ORProof/Keyed.lean": [
        "5a7c6fb2e7a1974177a4aa44ce6a23c319a87566afdd423235e2694302f98d40",
        "509b144079fb30a1b793fd4b41b4cb4bc7cab101f4420a4a9b27f97bd81e9c6a"
    ],
    "formal/ORProof/KeyedDomain.lean": [
        "4615e3cfb752ccb98d74e5a53428d89400a4d96ed2b0d523bd8156e799d746d5",
        "9cc673907f1b579bae424a4cb36533df22fb798c029246279fadd0519d544bc6"
    ],
    "formal/ORProof/KeyedVisits.lean": [
        "34ec95978d4a01a4ffbd0c88c4ad2a03f7612371f7de018d8d4a079b799a912b",
        "d0522aab31268362d3fd23585eed216b4b268b647ab4d27b7a909e7adfae09af"
    ],
    "formal/expected.py": [
        "577a161f5afff60164c3b95d0918cf2ea5015403b1c801afae0b3316c67702dd",
        "278e912af135c5bc8b1908bf5138609bde67a8e05dfd239116dd0c8081de4487"
    ],
    "formal/keyed.py": [
        "50ea0e06ed13dab26c95a367bff7411deec4ff535aef4585f2e311e21b581b11",
        "3e656a5e9f97286f7bd8c959fd7adab47ff061a570d8a521b331be3208dc57c4"
    ],
    "tests/KeyedDomain.lean": [
        "b651e6e53df9845b443cc685a115d960dce38038cdc1d59a6f9b2dded13ef6df",
        "b9368426b1c11d4e86327d393689228d8a6c8f8f2bf5398e8869128ccee1ca0a"
    ],
    "tests/test_keyed.py": [
        "4f052f9a111824093cc01cf47a569df8862e8872acbbe038d025763b4fb8447d",
        "d27c91d97fceae58abe1447a127ac67179fbeeef05f455a5ba4d0de5a43476db"
    ]
}


REVISION_SOURCE_SOURCES = {
    "checks/revision_source.py": "d7bc330c12e367612eadeaefb2cd42cfbb24cbaf246ad8a3c73565d719965353",
    "examples/tasks/schedule-longest-changes.json": "fb54ce15ed0508dfb9d883a46e6af1c9cd34ba1c7bbcdd4fd32c978185bcbf79",
    "tests/test_revision_source.py": "2b8ecb5263fd7b04cd1f1b93eb2cb6d888411ce3998818dcfdf99cdf8ff78a00"
}
REVISION_SOURCE_EDITS = {
    "checks/source_order.py": [
        "4979a949b46788e91be28fb3a0396c2399704c47dc0c1dc96ecffcb3b1a48ae8",
        "256fa6c6b82f4eec0bf55e5888371ed55050a8c8a8e1b9d56cfb8da5817ec38f"
    ],
    "checks/vector_order.py": [
        "5b6f7d862d95de69d3366af6a9902466e14b0a82728ef8eab79bbe32496bd75c",
        "df4b3d3128ae3adbfafd2e179ae9dfb5f0b4a40fe29bcf65cf5ba7db2861c167"
    ]
}


PAIRED_TIME_SOURCES = {
    "core/synthesis/timed.py": "e84dc771838b8400db72fea3b48c89c4a3cb9ebcd683f5299cb327aa88936543",
    "tests/test_timed.py": "8a089335a383702936ef2e20ccee91d99c1ca269cb98c67bb7a90991e145035b"
}
PAIRED_TIME_EDITS = {
    "core/synthesis/metered.py": [
        "0c4daf47668db660323bb61fb6ea26e9446d8a4241002de915e769f91b013d8a",
        "200ab887a8c8b6ce7102285729e13dfb48eec83cc4e3d9d91ed60ceff9c1470b"
    ],
    "frontends/paired.py": [
        "923ecf061a1a7a03d8a8dd0e4b4af5ed749905b102cc1fe72c966027417fe5ac",
        "84c0660b5d8eb4d71c14e3b4e91b0f556dce07438f90230fb56f369a6529869d"
    ]
}


KEYED_TYPES_SOURCES = {
    "formal/ORProof/KeyedTypes.lean": "d591b541eb10e3076d412bf416f5108996d57b2a2a302cfaec6b12867777a5db"
}
KEYED_TYPES_EDITS = {
    "formal/ORProof/Keyed.lean": [
        "509b144079fb30a1b793fd4b41b4cb4bc7cab101f4420a4a9b27f97bd81e9c6a",
        "2a403b82acae10ece149704e3ded5510491ac284668cc4daf303600e95202aa0"
    ],
    "formal/expected.py": [
        "278e912af135c5bc8b1908bf5138609bde67a8e05dfd239116dd0c8081de4487",
        "ec76a1a43101b952930d278482b7a7793f65e24dcd24e6ab1deb28b0aa7ffa62"
    ],
    "formal/keyed.py": [
        "3e656a5e9f97286f7bd8c959fd7adab47ff061a570d8a521b331be3208dc57c4",
        "6bd60044c5096048a1fa11a4f21bf59910836d829df112a3601e0fdaa8cb236f"
    ],
    "tests/test_expected.py": [
        "0cae3dcd0b2e7acef05e2fc944a920833bce541e64a95c6751bb859a2e8c86fc",
        "093907a12f51041f2428f1d3666429dd469ce029cc5c7a3a5c380b0984ce7a4c"
    ],
    "tests/test_keyed.py": [
        "d27c91d97fceae58abe1447a127ac67179fbeeef05f455a5ba4d0de5a43476db",
        "7b68650ba267fe7cd0d2303cf2cc50c7976c139d52babdb111445e7e2860f28c"
    ],
    "tests/test_keyed_rational.py": [
        "a564ba512d092ead44153f24388b991eeaffbb415d5c3d422359d02ebdb67256",
        "e57f4ab3a70f61acd572f48942d817dd5b3c3cadeb7cdef1bfe5df226c45dc11"
    ]
}


PRIOR_STATUS_EDITS = {
    "core/transition.py": [
        "e584ff0296be090dba212b3edd245a71fe9e46fee37920357bfc6f8d9f2f9074",
        "61deeb1cebd66f0f9a9a2bbfcfeae6103177c2e66ca218840d767ac5d64f1893"
    ],
    "formal/ORProof/Transition.lean": [
        "8eb6fdea950f8768e08bb9bb243d284ffb082b449053fec22fe64b9ee2234ce7",
        "0ca237c89ac7e74daa4442237b45b51b46202c0f2aab1c5b79bf584b44850d56"
    ],
    "formal/expected.py": [
        "ec76a1a43101b952930d278482b7a7793f65e24dcd24e6ab1deb28b0aa7ffa62",
        "521c21bfd01eb3e2afd0645f7a90dde08c4dfa7b00bc27216e23cfb2e989660a"
    ],
    "formal/semantics.py": [
        "d5e2509e65b9cc4af72bcc6a486b7cfc5138925092b3885c3455782106c0f9c2",
        "c3e118d2f8430c8282750627de0a8e8699339a53aec6fc5fec6108bb807f9d6d"
    ],
    "formal/transition.py": [
        "0c70e33212db2619f695cd86093d4313cd88d561d408a319f4fe78789881d23a",
        "ba3d57aac865e4dde3cdf8c809edd6eb2e7915d14586d546ab9512c31073c2c1"
    ],
    "tests/test_fixed_events.py": [
        "745882970cf6157ceca5cad70a67cdbc78ca8816f9f14731dd64bebe91cc5676",
        "e535d4fa09ec5c49ed94c1eca6f77d8b9e322feaa3ad81597ec39c04881d7591"
    ],
    "tests/test_transition.py": [
        "84682af3e94da27e25572c2dfe54b7dadb59672e4aa436d2201f1052161ab974",
        "ef7adbd62956d104eb2632e2f7c07da39d49801e346004d558540c581913d073"
    ]
}


KEYED_OPTIMUM_SOURCES = {
    "formal/ORProof/KeyedOptimal.lean": "b58d304bca02538fd39b0c10b7480fb6066e8b822607133d8bb6353e4ccdca9a",
    "tests/test_keyed_optimum.py": "c2510c20cec418a6e2daeab36a7b0807f62718376c3da81d37b3ffbab46230b7"
}
KEYED_OPTIMUM_EDITS = {
    "checks/finite_semantics.py": [
        "9e6257fb2c7fcbc6c377c5900df0287c58f57f557b9f276a0d8df4ce574ee4aa",
        "ba031672a0aed799aa20129bb60dff040b3c8ca29eb341141251b6075c0de5ec"
    ],
    "checks/keyed.py": [
        "120388ae533b73886244a95bbab95bd02259e54da2f0a6f771a8ac537973724a",
        "b11886f7537f806ca0ae4c9e7a650318027cc7d46e1aaf9da0ece7441f8f363f"
    ],
    "formal/expected.py": [
        "521c21bfd01eb3e2afd0645f7a90dde08c4dfa7b00bc27216e23cfb2e989660a",
        "bacd6c8a62b9fce86ab4d909ea0bf5572a9e01c69e065e96e47bd81087632467"
    ],
    "formal/keyed.py": [
        "6bd60044c5096048a1fa11a4f21bf59910836d829df112a3601e0fdaa8cb236f",
        "071bbaccd021c4a0fd55eca11b1114b67c7a896c765a9a99b8a5c9be7ffd3ac1"
    ]
}


EMPTY_KEYS_EDITS = {
    "checks/finite_semantics.py": [
        "ba031672a0aed799aa20129bb60dff040b3c8ca29eb341141251b6075c0de5ec",
        "e742b9242a36b1e0afb8bca9ed1b264ff39daa58654b50b38f5d9cb203afe258"
    ],
    "core/finite.py": [
        "f69cab369d7d79531b90e34188c7f4762c5f33551eb60be067a8bb85f2797d09",
        "1a70476fda1ae500f49ebdf32f5db25b40eb2f6f5326c84859d65ff834ccabd5"
    ],
    "tests/test_dynamic_keys.py": [
        "498f979408b9a810f2f7dc87042a2867053897fa8cbaed3d8ae90729ba182217",
        "439ffc151253dfb4d27a190695d7d80ff341fc9eef0d7efcfc1e99428c69458e"
    ],
    "tests/test_keyed.py": [
        "7b68650ba267fe7cd0d2303cf2cc50c7976c139d52babdb111445e7e2860f28c",
        "0725160e045eb05b29c59f696e382447af6dcade52140dc63a0768c1bbef9221"
    ]
}


TRAINING_CONTACTS_EDITS = {
    "core/synthesis/contacts.py": [
        "6b3bbd8bb73edb7bb391e91ebecb8c35926a346714171e3d172ebcdd82db5a8b",
        "5d4ee7efff806e2273a10886ce582dec7b7b0ceac763adf3c337bf12bdeb0265"
    ],
    "core/synthesis/timed.py": [
        "e84dc771838b8400db72fea3b48c89c4a3cb9ebcd683f5299cb327aa88936543",
        "26d7a1e3a9b80add3fc3e4402ff5ad9d5e40501c17ddb95074e242446c7bb236"
    ],
    "frontends/paired.py": [
        "84c0660b5d8eb4d71c14e3b4e91b0f556dce07438f90230fb56f369a6529869d",
        "207395abb625b5be3f0ddff1a00e2793bc4ce7083a757bfd9e43ba4c47d54d88"
    ],
    "tests/test_contacts.py": [
        "53b6a2a851423f4efc01311549702394ea800e600733b5e7c6f7d4dfe900fe74",
        "5d88e9ec66d6f935f1bf07157aae1b0dd803dd9237dade1f94ea5e35e78eaf4f"
    ]
}


MEASUREMENT_RATES_SOURCES = {
    "examples/production/capacity-rates.json": "89093cc1f0b1ed3da9f3429f311d4eacccaf13e6a460d7462a1ed3b96359ab53",
    "examples/production/capacity-times.json": "8fa6ec6400f0a113a87ac3c11627ca00eae39f0553744b992372309e98c319f1",
    "tests/test_rates.py": "5733a35b8d11d4bd5fcd41cc2df7b1a01468f4b7536987b9b18c1cfb7cb7d1a0"
}
MEASUREMENT_RATES_EDITS = {
    "core/measurements.py": [
        "82ac3ecbbcfa051cc82beae30bf0ba6ada289dd50173f950c460edb53d1c4474",
        "d5af81e9c4c582746e479c7599b7e510643126c14429fc4086b9f996881f16a9"
    ],
    "frontends/capacity.py": [
        "ab9a8c6233a8e68b385e3a10957a790508862615f22c07ef93e85d19c031fc1a",
        "1f0bbbcee32d950610b1b1d16b4f6b2c502b1577690feaf6d0019d1151d87c6f"
    ]
}


COST_PREFIX_SOURCES = {
    "tests/test_cost_prefix.py": "855838df29847cbc3d003e32e086ba00e90d0495568022de85cbf18d2c78975e"
}
COST_PREFIX_EDITS = {
    "checks/task_cost.py": [
        "2063a1d7dbdcef11a7d108babe336dd430603e60b98b711d52495ff3498f29f3",
        "40a5007ccd478f619e0a3bd18055e31d8ce771a43de048c1c987619afeb70ee0"
    ]
}


CLOSE_ONE_SOURCES = {
    "checks/acceptance/evidence/bcee359/close-01/full-events.observations.json": "d0206d42201416bddca1663e7a7c4fa6de161e247e8eff474b269df5e9375b72",
    "checks/acceptance/evidence/bcee359/close-01/full-library.observations.json": "876da2d4f67e47f46ea85b75a0d9ae97d194d6e52677f74d818a825b5b271007",
    "checks/acceptance/evidence/bcee359/close-01/transfer-tests.json": "e020b95bb9a77682610e03b9bebe0182a224ce1c634d0f0fb50049ea26b2bf70",
    "checks/close_review.py": "9312404afc9baae273cf9008f6ec40d90954d58befa41501e9daa4db60f6742e",
    "checks/dispatch_observations.py": "a675e0d627343192603201dedde93d18a45809d1e06a00119733f3636f69dba7",
    "checks/dispatch_review.py": "d7fa7a3bd5c9541e78860ba6391925cae498b2ffdee3f56c9fcf83f53ad8996c",
    "checks/library_observations.py": "c82f95a9f3cc29660727633a9576a72b705d2f8f7402880e841cc5cc2fbe181e",
    "checks/library_review.py": "fe77c3908487b825bbdf0e2004267ac72d1d166b80008c24c30acdeef92c8d1b",
    "checks/test_close_review.py": "47ac9dddf6b6d000b19a4eb0c9e28a1029c98465c19e7c89f8a1e56d534ca01b"
}


CLOSE_TWO_SOURCES = {
    "checks/acceptance/evidence/bcee359/close-02/full-business.observations.json": "0ec7b42ed8517fc6b07da7cd442baf4809ba19cbf16adae12f8f002caa35d13f",
    "checks/acceptance/evidence/bcee359/close-02/full-delivery.observations.json": "316e712fbfe25c80cbb64f94164fe850879168ad414575129fbc9dd7be005576",
    "checks/acceptance/evidence/bcee359/close-02/full-scale.observations.json": "2cb4765d70afc2977b765c3a5142dd85adcbbbe438b6a3bb03ae6aa843315c72",
    "checks/acceptance/evidence/bcee359/close-02/intent-tests.json": "c95521d0ab9db96215b6c0b07f2c318ba5c895775260ca65370ee667b4654e7b",
    "checks/acceptance/evidence/bcee359/close-02/trust-tests.json": "3fe52b006c240df0a63672dafba82995bc7b454663d100a2a5f4ffe54e6d72ab",
    "checks/business_observations.py": "0b40ef5906ab00b9c99d2781d69663dfb9f969dd95b04282124d01505b7a0c09",
    "checks/business_review.py": "43bfdafa2df136083d8bbb8b249935c789e0bc8e6946f805a71c9a9fab3272e9",
    "checks/close_business.py": "cc40a3568bde8ad00d845d014029c941c6212dce09a09ef80d01a8b8165056f0",
    "checks/delivery_observations.py": "a35971d333934b107dbcc1d97438423eb799c73e0f09a76ab9e2a344fe409ad3",
    "checks/delivery_review.py": "067155b5dff64be304971ca099206d8da4908599173671e9fd89de4c6bdf5b6e",
    "checks/scale_observations.py": "c2b75f788c554cfa00da30a18c3f12c100ab979ce0b4c31154da9da6df9de66b",
    "checks/scale_review.py": "c2d153b0b5a3ac36dc1118c902edc7e42c50d82cddf6baa39d403eacc923a939",
    "checks/test_close_business.py": "d442c7976caf0dae78ba2a10498a8ba5aa082ad251da809a2598492e3b06db13"
}


CLOSE_THREE_SOURCES = {
    "checks/acceptance/evidence/bcee359/close-03/gates.observations.json": "7164165ea5e9c516a94d1c95d3322048676ac8ea343bd4a9d395c03656a0751e",
    "checks/gate_observations.py": "d02bb4e3af89743d65998988b4d27a3988331d23120f083786c3a3a1de395c7d",
    "checks/gate_review.py": "e46ed3318e8fe2c45c21a2ad53ceec7b8ddfbdc7a3d976ceedfed7a255759234",
    "checks/test_gate_review.py": "a10c0e89afa6f3e23bd30d8733a534399bfb4aea2021f1a4af61a3940e0208c4"
}


CLOSE_FOUR_SOURCES = {
    "checks/acceptance/evidence/bcee359/close-04/trial-controls.json": "07c895f6d086df7847130889897328efc0187793ac445188571889287ecde454",
    "checks/test_trial_controls.py": "1e397dc0625df62813d5729c63c0df1cea99034563c5f15e4900d45f9f81cc86",
    "checks/trial_controls.py": "11398997e9f76284985cac5b34f6ad011fbab7e2edf5cf59a9ef0caf256a5019",
    "checks/trial_controls_probe.py": "7f9b5ba3197a73886166af17bf3e67fac07e057c3fd935e950a37ccaf6691e38"
}


CLOSE_FIVE_SOURCES = {
    "checks/acceptance/evidence/bcee359/close-05/host-controls.json": "d308f65fba90ba57b69b0f124100af8b095e14d53bc88e52ae1228a9b0c96b18",
    "checks/host_controls.py": "65c6c5099686aaceaa73a3ed494e286a253f0bda628fbe21be244debb7bac197",
    "checks/host_controls_probe.py": "0d1ffe9a3ff3f6a38e6b15ad1bffb461605cc2d58aee99d701dc79820f04d641",
    "checks/test_host_controls.py": "ab39f68639f1cb088faf92a3b385c4e5ce92e4487d8d836288ff8804c4d47d2a"
}


CLOSE_SIX_SOURCES = {
    "checks/acceptance/evidence/bcee359/close-06/terms.json": "8e40512d4250d83d4e9075d23c92f829ecda66d77a889724e8bf1141f359d70a",
    "checks/frozen_terms.py": "acd578b5e48f254f041de00b2fb0a97dcb84afa5f65454e8379208b6abe3b932",
    "checks/frozen_terms_probe.py": "f861b7348b1340bbf295853ef0b1ae12c6b177a45adf12a398134add646192dd",
    "checks/test_frozen_terms.py": "71caabbc701a39c95f539cd5b8d1832c6fd176273cfe9041b39b8ee57fef29ea"
}


CLOSE_SEVEN_SOURCES = {
    "checks/acceptance/evidence/bcee359/close-07/cost-incomplete.json": "999656b211fe008addb3fcb0c2134e5ce16c7503079de898871e718d9fffc9eb",
    "checks/frozen_cost.py": "c0d2aa7d1b0694d1a4e3beafadeab201e64ed07dec21b1a353e29afc842efe01",
    "checks/frozen_cost_probe.py": "1463ffe18204eb03b4cba2d9352e1443b6753239b12de09c9b4705dbf838ada1",
    "checks/test_frozen_cost.py": "7bc2e05768356c2cb35380565759cd823d9863030264ea2d6ce2112515b4fd96"
}


CLOSE_EIGHT_SOURCES = {
    "checks/acceptance/evidence/bcee359/close-08/cost.json": "efaeba031a51aeb4036eb2e4b601fa36e79d3bfdabf926c52e8156cc6060d7a8"
}
CLOSE_EIGHT_EDITS = {
    "checks/frozen_cost.py": [
        "c0d2aa7d1b0694d1a4e3beafadeab201e64ed07dec21b1a353e29afc842efe01",
        "31ff1d862db28b9a7c4e6164cf3cd085e42cb8bb4e5278fb83ab9b6bbce76194"
    ],
    "checks/frozen_cost_probe.py": [
        "1463ffe18204eb03b4cba2d9352e1443b6753239b12de09c9b4705dbf838ada1",
        "5a5fb2d56113d1fcf2a694b48907b0efc4fc1850349551506f4660b1cd44bb7f"
    ],
    "checks/test_frozen_cost.py": [
        "7bc2e05768356c2cb35380565759cd823d9863030264ea2d6ce2112515b4fd96",
        "d497cce2c6cc86227aa303aa2c1d67af0fc51f41f93939f87ae2fc93a2a00655"
    ]
}


RETENTION_SOURCES = {
    "tests/retention.py": "4f766987a6606330ad0381daa6a25fff6d02da3791dc1e8b9ba53c54de7e3a57"
}
RETENTION_EDITS = {
    "core/guard_state.py": [
        "62a78beec6f0ade4fd53b7f6ce3046ae49c23385ddf0dfb9261df27be98c1da4",
        "4ebf24bd0b515ba09759d6f9b251bc9d957caeb06080f4b30381aee4a5b65c6f"
    ],
    "frontends/guarded.py": [
        "fbf22573ca1cc5b30252c56a9705662ef88dd5c93cf8b79700e6b9254f457a34",
        "ec1852e88f785ed7ccf867e961af7d9f717ee9420cbaa963e4d57ed484252f86"
    ],
    "tests/test_guarded.py": [
        "c082185313c05779945664985b96d5e80f2086f5386136b6a927957ae7cdc897",
        "535c4c42448a7509f32941f966ae68d8b61c197360da3ed5879b2cd073ebc8d8"
    ]
}


CLOSE_NINE_SOURCES = {
    "checks/acceptance/evidence/bcee359/close-09/workers.json": "24def3424b2c1bd56a965c55bfc06866d99d568a73bce58421764b04bd97dc57",
    "checks/test_worker_review.py": "0451b5a24c07ecaea56403d24a368e28badca9b02483f967f2e4d0a9d965853b",
    "checks/worker_probe.py": "03dd02b4a6c4c054041e3777be3409a222e2f10a4f513d7b673d08dd882b01fc",
    "checks/worker_review.py": "d9e1e40d58eb01953c3466421c9d233e2d62b4b161ec7438e760309d3ae59b4c"
}
CLOSE_NINE_EDITS = {}


EXPIRY_SOURCES = {
    "tests/retention_linux.py": "e5c1eabb412c106ee81f1a157f55ac5817d827e93d9a0a03984ee9da2d301efd"
}
EXPIRY_EDITS = {}


GRANT_LOCK_SOURCES = {}
GRANT_LOCK_EDITS = {
    "core/guard_state.py": [
        "4ebf24bd0b515ba09759d6f9b251bc9d957caeb06080f4b30381aee4a5b65c6f",
        "a644dca498234d4f7cbb7a416d66a945b0c9f84ede061402cb37b680fa066618"
    ],
    "frontends/guarded.py": [
        "ec1852e88f785ed7ccf867e961af7d9f717ee9420cbaa963e4d57ed484252f86",
        "68947d93e90ab44a17071e0356405841c03966a7ed452c3631d181580f4ac725"
    ],
    "tests/retention.py": [
        "4f766987a6606330ad0381daa6a25fff6d02da3791dc1e8b9ba53c54de7e3a57",
        "4bf1feadc73a3cb896c0a5ea55095b74ad95e2349993b68fb14ce401520cabb1"
    ],
    "tests/test_guarded.py": [
        "535c4c42448a7509f32941f966ae68d8b61c197360da3ed5879b2cd073ebc8d8",
        "927367d537cf1369a72694ea3b586f5e300ce6da32a8e20c32f88c20511cd848"
    ]
}


RETENTION_REVIEW_SOURCES = {
    "checks/acceptance/evidence/e66ab50/controls.json": "f66eaa770c780db17491c712448d21c8aa16f2c5888e8cfcdcaf85a0c49d56fb",
    "checks/acceptance/evidence/e66ab50/cost.json": "53123325f9ffff2a1cf0a344483a0c9fb41284dd9bf660c449c72e5accce49f7",
    "checks/acceptance/evidence/e66ab50/portable.json": "c32868130cdd1d20dc266b450624dea9c5721dd74eab63bc0bafba292b60826d",
    "checks/acceptance/evidence/e66ab50/retention.json": "441df4c5e971234264c80abdb7828c15c460fee5c663dfa958a6824cc3ea810f",
    "checks/acceptance/evidence/e66ab50/tasks.zip": "b7b257cf57eec929d941b06abe0b74eb64e3fdbfe08612c1cd3d064632110baf",
    "checks/acceptance/evidence/e66ab50/terms.json": "f913c6f5dc879187debf7669efc456888fcc8d77f82e25bbdb6436648e669c8d",
    "checks/acceptance/evidence/e66ab50/workers.json": "a3bb7cee28daaa6f8d61cca493d726fe449bb76a494911b1a97cf4fb13fa0802",
    "checks/retention_candidate.py": "279900cf8af6a691346bc328cf196753dfc56dc9b128845c295d9a41cc5f7903",
    "checks/retention_controls.py": "22c50528e696124abab4ed5def28573a5ae9144a0015aa01b1e05650086abe8d",
    "checks/retention_math.py": "08d5362161488d7aea893c263fd8b8433aecca822184c84623f18319a7fb2d2a",
    "checks/retention_probe.py": "59554a94948833366f0b426748a59db89e93643d4ae8da8a4cd2d6cdf8e81d03",
    "checks/test_retention_candidate.py": "32d282a1a3074efcbb86df9558afaf99effd9f46a56ed15033907fc7c480e9d6"
}
RETENTION_REVIEW_EDITS = {
    "checks/worker_review.py": [
        "d9e1e40d58eb01953c3466421c9d233e2d62b4b161ec7438e760309d3ae59b4c",
        "4d7c106b351cb2c5427e5c21aec818bd7185423f81c7478d86513f065805ff96"
    ]
}


RETENTION_DELIVERY_SOURCES = {
    "checks/acceptance/evidence/e66ab50/interfaces.json": "b7a1a95dec39a829c8d832c4edbed759e26b654318bdc9ee91fb35d25919b32f",
    "checks/acceptance/evidence/e66ab50/regression.json": "6f29046f26d111ab84c3adc1fa5c9995da4b3174be257920cab6eec1b1ba3b41",
    "checks/acceptance/evidence/e66ab50/retry.json": "34f44f88978b9131896557c83ba30e9aa140b15d541044fbdcba94c09e52f18b",
    "checks/retention_delivery.py": "3add5a3f381a3c7eb32bab5b6a6338290c647e43e17f9e77e3d52062235a8a3c",
    "checks/retention_regression.py": "0ae08dd73e3f7220f9c18078f88fff1e3d99b7a39fbdc618d10c8127d81d0ce4",
    "checks/test_retention_delivery.py": "3cb27b5c279e9125e737a793e4b7a7a44314353a1a08637cf9b55779af4cb96a"
}
RETENTION_DELIVERY_EDITS = {}


RETENTION_BACKUP_SOURCES = {
    "checks/acceptance/evidence/e66ab50/backup.json": "d9d81d9b66be5a25665dd7f60a9e402f9acc1465ca358a00771a40483c225081",
    "checks/retention_backup.py": "e1858e1ebf1892987b490f699881273c85eb8fd3c366c24bb9ee95f358611051",
    "checks/retention_drill.py": "1e7c333d7c3c82cbcc12d9cb9beae6ac300c389c71f6bc589baa14cbae4a3608",
    "checks/test_retention_backup.py": "19a70b42ef8e171a1547825152fa6d28873acdac5bd2b650d613bfbfacba2710"
}
RETENTION_BACKUP_EDITS = {}


QUEUE_WORK_SOURCES = {
    "formal/ORProof/QueueWork.lean": "9d7f465df50968c6d9302d9c6b72b1965f5f7331fbb45a33250e1544de3c123d",
    "tests/test_queue_work.py": "1cb2d3b82a4666d0335491061a5bcca584c7e7c984e8a7c4c10f117a475bcb81"
}
QUEUE_WORK_EDITS = {
    "formal/enclosure.py": [
        "b628b7980959f33e58adfaed524147a9bd9dd486e59aad483bbdb9fb669b8860",
        "7f75a70d9b74b6aec14989e3849c841f96d69b163f5f4d596a3a4cb75af485e1"
    ],
    "formal/queue_proof.py": [
        "b066ddf890cf608d897e7c5a62c5594830d3033863f4883dd6d7f67e1c773ae8",
        "9fcb85c81379ccf71cc49b7431b1149af27fba615ccd6f8da2bb7518d7c5c4e4"
    ]
}


DESCENT_SOURCES = {
    "formal/ORProof/Descent.lean": "e677fd9ef49e84b75e4dfd0a5a5d04048f5ce5612f5c3f0b8a8f5e8370aa9679",
    "tests/test_descent.py": "2612595d68abbc7744c60ca9a03834fa092b71cef53be3f390e5e42a4cbaaca3"
}
DESCENT_EDITS = {
    "formal/reversal.py": [
        "663f6ef7d35ac6605073871691efa7f8d176e67f9f643ee43cba06873f5b7b29",
        "95b0abafcf4bdf3f9d3f5140cd197baf06f1db2a483a7a347d2d0d9ae0fa01ad"
    ],
    "library/two_opt.py": [
        "22453c7da6d9d8a3e955dbae2662741c2d2e10c53571b28a03ebd930a6395c5f",
        "b9b36b74daff399b082add45bfe6cb92a0ccb87a0f5c2f7979117121a9cd2df7"
    ]
}


REAL_BOUNDS_SOURCES = {
    "core/analysis/polynomial.py": "37b843971b7f97d805356130f615f28aa0a1c6a2dc3bf91e9c1446ff57f2f6cc",
    "formal/bridge/RealBounds.lean": "82793ca945f98b489435ad20af690f9fd158920b7098c5cd5879d2ca7b55f0a7",
    "formal/polynomial.py": "74d1126b3d71828b8a7c340012b08fd695184cf71ee13cd4a42ac589e4cda3c4",
    "frontends/polynomial.py": "feb7f6ab025c8b5647ae6dc156c2e8f87fa9f939f9bcebaae0819ff373414cce",
    "tests/mathlib_polynomial.py": "1556a4392fe11ee6d78f673cab64829ac204619ce5daa54679859c8ab967b524",
    "tests/test_polynomial.py": "75844235753e37bb8c00491220ada1881b4afc804c762393d3fbed8afbd0142f"
}
REAL_BOUNDS_EDITS = {}


HISTORY_POLICIES_SOURCES = {
    "core/analysis/histories.py": "3ac9c6b542fec7ed21461b2a398444b9ce0fd6d2feff93260f789bfe5eed49e7",
    "examples/scopes/two-stage-candidate.json": "167434655d84b882c79d61274e9ef9a54508348d7e13563a17802c98ac2a49ee",
    "examples/scopes/two-stage.json": "5f9086ff2c33a6fc7f3f6d0c03ee47aa9f9d413bd7400b9f4e783b87a64c7a64",
    "formal/ORProof/Histories.lean": "effbc27f3117e6c986cb818420c9a600493c1bcda8c13ea3f1d946e66956e061",
    "formal/histories.py": "816d1e3c5a50c52573cad43e5f57409b42e28b3b839ea30081fe5dfdcf22ba9e",
    "frontends/histories.py": "420632accdfebf0f38fc3e20655429d1bd57d611b9c75a013db9c73911b6077d",
    "tests/test_histories.py": "ac51c66e92e72454b3273b03ec26d260fd77dd0bd9f948a00cca37703abac22b"
}
HISTORY_POLICIES_EDITS = {
    "core/analysis/scopes.py": [
        "2d1d62ead1200785071163ad811c01c9f18e8fa1969be4c3dc0f7fca29564695",
        "7a3a1cefeb2d2bc86c93455fe8e3ebcaa3fc690d2e750d142e30be45b23bf32a"
    ]
}


BELLMAN_SOURCES = {
    "core/analysis/bellman.py": "7aa3d0d980878dbd146074e4e6673ed6f2208c80a79ae97ecc0ecb8db36ad161",
    "examples/scopes/maintenance-candidate.json": "21e42adc0ec392938ecb74a9c9880056d3d25dad74ef46ee921791df326b393d",
    "examples/scopes/maintenance.json": "48ced7051d23a995fa91c6ab153cdabfa8ec77b40f97aeaca687a97ad77a2c97",
    "formal/ORProof/Bellman.lean": "f05f30f2259bc55e6faa35aa6b0df21c9a32eea4c26d91449974a4501b2ac16e",
    "formal/bellman.py": "55b5d2011afd1d15b30bff01dbe13a8f7b8098161dc7c48699b3fccda90fb8fb",
    "frontends/bellman.py": "02e2e72f88b94de096a8ae57b7463f972fb868c27edfaace3da6e2dde0eb4872",
    "frontends/scope_proof.py": "a5fc7457d0fc8172dc20bcdb675c32435a6711e4e789eb91632bc6e91509ef35",
    "tests/test_bellman.py": "264addf2f02be5f96d4d2eba2a49f7faf0994570ca3e891d7d6f8dbfd5945ac1"
}
BELLMAN_EDITS = {
    "core/analysis/scopes.py": [
        "7a3a1cefeb2d2bc86c93455fe8e3ebcaa3fc690d2e750d142e30be45b23bf32a",
        "89776bf6d8719ce8e85578366939962e398ab04cc9882615755b9871176c7d70"
    ],
    "frontends/histories.py": [
        "420632accdfebf0f38fc3e20655429d1bd57d611b9c75a013db9c73911b6077d",
        "a80359bae09be29819061efa95746ba8ed13f259cb3fcfbf0194ef127d2ab7b7"
    ]
}


BENDERS_SOURCES = {
    "core/analysis/decomposition.py": "91c10941e0242fcad59a3f762d5fecb6d106d5d769e0387cc1558033f4c7c3a7",
    "examples/scopes/depots-candidate.json": "3da7cf5264d0e918572d48dac201d9fca0f4a6506d62c544b246305d9928332e",
    "examples/scopes/depots.json": "67d3223bce21937b535d7fe2f5fce4df0cf388eb39e77f23cec090f9e0563b05",
    "formal/ORProof/Benders.lean": "5403a868e196278daa566ab6d7986ce15663b2249ad3954dce22d3fc1b0cd8a9",
    "formal/decomposition.py": "efa612e1fe1ccbd526a641e83e09a067d1a8af3a5a5bac295bb6771aca4114d0",
    "frontends/decomposition.py": "7f90739a509016c1ba979468b92eb6b28db7aa255c2ce270b88bba14e4e4d38c",
    "tests/test_decomposition.py": "010796bd042e6b41511809c99afb6006f4e9c0ea6209171593789c78ebadc91b"
}
BENDERS_EDITS = {}


OBSERVATION_TIMING_SOURCES = {
    "core/analysis/timing.py": "9a2f55612dc8938650c4e33a2dd8baca13fe3d5b5676467bc613e6d1d4a51730",
    "examples/production/periods-ab-policy.json": "c708803d71ed8a439310cea70a2229f459f76ece8a41551394f8e1b41fc177f9",
    "examples/production/periods-bc-policy.json": "f54aa559c3bf232f03bdfec885f6c9646c6134ceee9c4e828bf1dc90d45f7b77",
    "formal/ORProof/Timing.lean": "a056cc7a81446048614ac9f341b4f564fa4468dc3f38c4ffd0bbd2d639e65991",
    "formal/timing.py": "20071f5746f205900726a7eda474890508161a2ee681ff41da0583d35f45578d",
    "frontends/timing.py": "4ef8b603149f2424f4ac076ca3596150e12786e1b4fe5d48dadec854b8ca936c",
    "tests/test_timing.py": "f4c620a08abab2442af0545957304417188645719db3253369474e3b615ea652"
}
OBSERVATION_TIMING_EDITS = {}


PATH_EXECUTION_SOURCES = {
    "core/analysis/path_execution.py": "445d66d1bbe21bd89d1b9a9ca6502ca8794b71a2e9b1cba40f9fe8864a98e079",
    "examples/program/obligations/execution.json": "0ec5bbcac24618acb3f8643025fef1600cd9dc6c641c1b70dba67808e92024b7",
    "formal/ORProof/PathExecution.lean": "4b82e1482fd405d7bcc259685a4bd65b59c1db75e27ccc2f5bce76c0c9fc1a42",
    "formal/path_execution.py": "f4ffe7427dfc54a8a2a4320232427ca4691921986ac78ad760b34b5247b7606f",
    "frontends/path_execution.py": "c56bed70f787373ee543495cb1a246066727cb00b461e3cf1eb39326cd580289",
    "tests/test_path_execution.py": "4772b34bd5cc727c954ebbf3bf4908b5ee1105503e3ef2520fc81aeed58adcd6"
}
PATH_EXECUTION_EDITS = {}


STACK_EXECUTION_SOURCES = {
    "formal/ORProof/StackDecode.lean": "23bc143148ba56dda3090ca91a33d269079ba2e59ad143112632be9a6f095fb0",
    "formal/ORProof/StackMachine.lean": "7e04a27f80a43706dffa3ab2030e1d6a42790e57ab6704c7dc3b484432db915f",
    "formal/stack_machine.py": "5302bd40c2c19ad5be616440c857602c81a78bf78ff3e79ac6bdef03e6beadbb",
    "frontends/stack_machine.py": "f1e5d017aec62f67969168e8f5a14815cc42520ba1e39c30bbf06fa0f74f03a3",
    "tests/test_stack_machine.py": "6c85347fcf49b36fe3cc05f3425e1cd72da777dd2ba8d890d83a1fd483403cf3"
}
STACK_EXECUTION_EDITS = {}


STACK_PATHS_SOURCES = {
    "examples/program/batches.orp": "bc961f5483b1ee28b15e5b5b2ba3d2043ef0458baede3cc7f3335071d2e727d3",
    "examples/tasks/schedule-batches.json": "d3371862e7b2cdb48a808a70d0e9bb9379b5586bdeb7663cdad69ebe1a07cac1",
    "formal/ORProof/StackPaths.lean": "fd3d43818708dbcb00764d4afde2d2525a872fdf161226301599a4cd544a9593",
    "formal/stack_paths.py": "f390a6ffb18b6c4dacfee934488f44f84dfafad2deddfde79691e6d125077687",
    "tests/test_stack_paths.py": "eaaf86a5424054aac66064ae92a5f72672c542c46ece85c526536f536c805114"
}
STACK_PATHS_EDITS = {
    "formal/ORProof/StackDecode.lean": [
        "23bc143148ba56dda3090ca91a33d269079ba2e59ad143112632be9a6f095fb0",
        "9de555b9a729ad697bba3e77ab40e5efb79a1f110e9471c6308191d3de4c7ccc"
    ],
    "formal/ORProof/StackMachine.lean": [
        "7e04a27f80a43706dffa3ab2030e1d6a42790e57ab6704c7dc3b484432db915f",
        "ed7ad23afc6098153539c5b164dd773098aa5c6b2c6d3e455ee8b9238498b431"
    ],
    "frontends/stack_machine.py": [
        "f1e5d017aec62f67969168e8f5a14815cc42520ba1e39c30bbf06fa0f74f03a3",
        "215c75aaa63e924a46149bdc98b8dece769b1fa12738ce55a2de9e4f93c97364"
    ]
}


FAMILY_COST_SOURCES = {
    "examples/program/obligations/combined.orp": "c9f352e6daa8474f95e02852cca653322273ee4175991da47d7c2217ea5af4c0",
    "examples/program/obligations/nested.orp": "3057a1165e1a2129d4767b5430bae325baae5b4f7fdd3d1c40fcffd58857764c",
    "examples/program/obligations/recursive.orp": "c2e4746d886745392242fe9f4d001f242d946654c1a04ce59f4d9551d0636a0e",
    "formal/ORProof/FamilyCost.lean": "caa38b0146a3d53507b18ff412612f4ffb0f5ff72a961fd0f1a89ff5f970e998",
    "formal/family_cost.py": "a540c57d97ab34618835b46c74afcf400e0968c972787c9039709d3fede44c5c",
    "formal/potentials.py": "c5834f05222e2690a362e979650e516e78d6bfbd96a2dca63a0dac01b8c11756",
    "frontends/family_cost.py": "97d391f1f1bccfa04126d6b3a531205d2a59248cffa0fa5184037300c25af900",
    "tests/test_family_cost.py": "6b2dcc5610d878439f37df7cc43924f16b40163963a03c3d54ac0021db44ff99"
}
FAMILY_COST_EDITS = {
    "formal/stack_machine.py": [
        "5302bd40c2c19ad5be616440c857602c81a78bf78ff3e79ac6bdef03e6beadbb",
        "f723971e20a7d0a69ae3d3563a572e0fc20414bb9bc9f284997b70df43763c2b"
    ],
    "tests/test_local_proofs.py": [
        "ab443adf608ac6de78de5b372d5394292c3227cf6e4d0617fe6aad942c4f5f14",
        "42f1d0e7e6015e148d257d6328d1a18ea3590e3cb1a55613300038e68c978ba7"
    ]
}


VECTOR_FOLD_SOURCES = {
    "examples/analysis/scan.json": "1d8d0ed6f28ec6e2fcb8ae46d3a94c6bbb65ef5c5c2708e3e3ee54d7bad5155f",
    "examples/analysis/select.json": "5aeff83934fec7a01008d1c7f4faaae025b0373e9d66516fac80022a31376889",
    "examples/contracts/family_feasible.json": "bc15043966b86003ddf2de3752554187023b212d80a6767fdb04aa6e38b64643",
    "examples/independent.json": "669d821e7f3d9689f390a5d7eb91ec09696f2f508392fb1b9d23200b8ef4e704",
    "examples/program/obligations/scan-inputs.json": "4f84e7a6be6a41456ced38b6a81c0e853ea99f6971b8b5cba6a5420c12b07cac",
    "examples/program/obligations/scan.json": "cc9ed418355a7ed240d56d7919d61ec819ae118c5509ece73cbbb090b62eb3f4",
    "examples/program/obligations/select-inputs.json": "63f0c7c2093de6a95cd162f59e020811bfe4099b4faac321f50fa52114a87d70",
    "examples/program/obligations/select.json": "25a07280e9708242e56beaab590a1aaca1eaaf61010692708b29d1dc173cbd79",
    "examples/program/obligations/select.orp": "49b4b8089a3f1d470666b070367990a7ddf793b7e9ce97155869888c0d0bd8af",
    "formal/ORProof/VectorFold.lean": "e914592d5e030b0dd5dbcd859fc258d004f26282086641e0643ab48f9822e5eb",
    "formal/vector_fold.py": "a952f3db32a0da12f3e0f3a8758a6a8c82fc85389407c976fa28b2153b824b2a",
    "tests/test_vector_fold.py": "1291c629beafae212be2e011c3fcc9a8bb14456b1ead5b3f5d184bdecf073eca"
}
VECTOR_FOLD_EDITS = {
    "core/analysis/evidence.py": [
        "b6b4e159b43293d564fb47d4f4cc21654d4ff9f24895123f74d459a4710be6ff",
        "825c9a9f355efd2875754e63c31844c65b1d23c8bdc07b56b3de7188120ceec6"
    ],
    "core/analysis/spec.py": [
        "d4e1927d90438ebb01c80fcbaa02da48c652b850811b7ae60efc5ee74936018d",
        "7872de80632b61d818028f66584f538d77b38fa9c038f6a32cf79ec89b5eccaf"
    ],
    "core/program/runtime.py": [
        "dd1c1653b7df405766ac2f2d88111d8186043774f859d38494ec28fc723442aa",
        "b3a3461af26cb2a45fc57f459c4371f73131ad6fbdbbada8d3ff7705e15a8cf9"
    ],
    "frontends/family_cost.py": [
        "97d391f1f1bccfa04126d6b3a531205d2a59248cffa0fa5184037300c25af900",
        "e97bb4a10c16936b14d091589dcb414dcae8c3cf97c2cdc42c37144917c24411"
    ]
}


PREFIX_COMPARISON_SOURCES = {
    "examples/program/obligations/quota-analysis.json": "6bd971c2d8447f24a6e9d169d22d440ab36e3e74bcb8f700f4a327f9fb607d24",
    "examples/program/obligations/quota-comparison.json": "5175798eb1f62d14c53a43bad7a3652c4c7c67301789885e0cabb9da9a143682",
    "examples/program/obligations/quota-inputs.json": "38ad93738fe21278f761aa41d13a24d0cc83d492feb5af18d8f7a635a808db57",
    "examples/program/obligations/quota-problem.json": "79a0ca088cc78f608997ad51347278d39131614858857122023f6c31872f952a",
    "examples/program/obligations/quota.json": "abd64e68341963709054ea8e8b03a9ab24d1291427c8738bcfe610cffe2a9e22",
    "examples/program/obligations/quota.orp": "89a41385c57ba45f4522a9bdc5dc9d084f3a44cf46040cea95d1b33aab6a87de",
    "examples/program/obligations/sizes-analysis.json": "124135461666f7155a3dbfb3d54142b52c41ed940dec452596fbef40f2347278",
    "examples/program/obligations/sizes-contract.json": "f813810f636549aca58f2adfb0a771630198d6ca5a4123d47b4a7ffd2d8f528d",
    "examples/program/obligations/sizes-inputs.json": "979a225e643022f042c0d91a52ed3d882fca79e4df63543ab2a62b92ebbdf905",
    "examples/program/obligations/sizes-problem.json": "0ba705a9a48ca97945110c740757b7da16ac1c70c95f440a138590d9a8740d47",
    "examples/program/obligations/sizes.json": "6d1eecd48703efd6b9717ce752f07a8a0b22e036a8d9c2248fcf350331081e9f",
    "examples/program/obligations/sizes.orp": "0d30cb198fddc052d795aeb0ef6c240ade13eeeb0849f459376abc756df01a08",
    "formal/ORProof/PrefixComparison.lean": "25900e9560073e5551db328c04d86b51557cfefc872180a6d7b4429a78142f27",
    "formal/prefix_comparison.py": "705c0fa753a3a44909ce13b409340fcc4a9208c7f991f7d2e84ff1d4d70f0702",
    "tests/test_prefix_comparison.py": "c928d0dfa1117ff80b1499f70936071624c93a22fa28707cb5ae397c166ebf5a"
}
PREFIX_COMPARISON_EDITS = {
    "formal/vector_fold.py": [
        "a952f3db32a0da12f3e0f3a8758a6a8c82fc85389407c976fa28b2153b824b2a",
        "72f9268e4221df414a7d5f7837d99646e35be5ff1be769cce3dd2952ced9f8fb"
    ],
    "frontends/family_cost.py": [
        "e97bb4a10c16936b14d091589dcb414dcae8c3cf97c2cdc42c37144917c24411",
        "38bfe0fc0ac6486aba962a3f428d8a708c06378544952162f5c58fce0e7ca28e"
    ],
    "tests/test_vector_fold.py": [
        "1291c629beafae212be2e011c3fcc9a8bb14456b1ead5b3f5d184bdecf073eca",
        "10fc18d4b4eda5d74b70d91a1051be89fcfed821692144c7d1fce6c5f0640aa5"
    ]
}


STACK_REFINEMENT_SOURCES = {
    "formal/ORProof/StackRefinement.lean": "340fef637400a248d0f6b2d18a34ab2d4092a477142f1c9344b8d55582beeac6",
    "formal/stack_refinement.py": "57525435a058f5b0fb0dd686620c453bf8e92dbca8be20cf6a5bf0354bfa5396",
    "tests/test_stack_refinement.py": "1fbc921353d5fff73f8a1a17439233fdef446be35873ce9862f8fce2c8221e77"
}
STACK_REFINEMENT_EDITS = {
    "formal/vector_fold.py": [
        "72f9268e4221df414a7d5f7837d99646e35be5ff1be769cce3dd2952ced9f8fb",
        "08cadfad7dc5c39c825bed67e126fd9fad33c3b17642df7aaec2953d37c7cfd5"
    ],
    "frontends/family_cost.py": [
        "38bfe0fc0ac6486aba962a3f428d8a708c06378544952162f5c58fce0e7ca28e",
        "207fc69019ecb345cce7dcd342aac43e87fa30a3be0ec3735a23859b94f40d8b"
    ],
    "tests/test_prefix_comparison.py": [
        "c928d0dfa1117ff80b1499f70936071624c93a22fa28707cb5ae397c166ebf5a",
        "f2cbcfb852efdb15461a2b4bca8c59bc120050c588368a8af7ee4663032a2412"
    ],
    "tests/test_vector_fold.py": [
        "10fc18d4b4eda5d74b70d91a1051be89fcfed821692144c7d1fce6c5f0640aa5",
        "4a1cf1d1dbcb73af23a86b0f59df12a0060bdbfd723d522c1a0d759f5c5210d0"
    ]
}


FAMILY_REVISIONS_SOURCES = {
    "examples/program/obligations/execution-revisions.json": "1cb4c2500bacc22a2184fca597b3faf33a01b5aa81d7f475044e5a8d65e235a2",
    "examples/program/obligations/sizes-guard.orp": "7aa68becb747ad64ceda835ee60ecada1d556dcb892244f4b8b0787e9da8331d",
    "examples/program/obligations/sizes-revisions.json": "8a0302c5a1b93e433cfdc5746316c7b38ebf35582e300cf2077aff5f6584b0a2",
    "examples/program/obligations/sizes-score.orp": "dc78bbac1b5ec33fe422d29d4062a400998676f8438551889082cbcc201bebe4",
    "formal/family_parts.py": "53e77d504b2f6dd33c2e93a9028cd071ed43e1708f90eb48f729b0d5014d428b",
    "frontends/family_revisions.py": "12c66b6a6d46789370cd5840a6105f99b85acd95a57dc423fb83fd4d6a4f3ae8",
    "tests/test_family_revisions.py": "2d3dbea6c6947dd17577ee3e3405472899517cec1853b59fd1281142bcb03a35"
}
FAMILY_REVISIONS_EDITS = {
    "formal/family_cost.py": [
        "a540c57d97ab34618835b46c74afcf400e0968c972787c9039709d3fede44c5c",
        "ffd7c9e4e954d10b8499c30a0c39e9a26a81df4af903989a02e7df3fd48986a2"
    ],
    "formal/stack_refinement.py": [
        "57525435a058f5b0fb0dd686620c453bf8e92dbca8be20cf6a5bf0354bfa5396",
        "a9ff6ddd777d11daf587e8961b04d70b7aaba51500c2b3038ee39d70fbf4db2d"
    ],
    "formal/vector_fold.py": [
        "08cadfad7dc5c39c825bed67e126fd9fad33c3b17642df7aaec2953d37c7cfd5",
        "c50e75c3f98702500cbc87dbcfdf6ac4cd026a584211e927e21f089497b41ba9"
    ],
    "frontends/family_cost.py": [
        "207fc69019ecb345cce7dcd342aac43e87fa30a3be0ec3735a23859b94f40d8b",
        "4dfec9212661b684caa73bbb85c6801d5363cc7642a314632de2847f71850a2a"
    ]
}


EXACT_COMPARISON_SOURCES = {
    "formal/ORProof/Selection.lean": "765c1245df7b9610dc0a25916f819705b842281ba18b8d56ec3fb4691215cf5d",
    "formal/selection.py": "37ef67850b384b8a5057fd64a2243070c0c253f0317d082d447e8dfec043886c",
    "frontends/exact_comparison.py": "7bac371df34d94f7375e22ef8639671efa67f67874198edfaaeb445366ab3361",
    "tests/test_exact_comparison.py": "8a2d4f888e61e8755a72d8109a7c4d2eb92c6f28c3301918280a9f6b93658acf"
}
EXACT_COMPARISON_EDITS = {
    "formal/ORProof/Policy.lean": [
        "7c540c7c5f7d68a90f431ab91690527ea464262e736d379cc36bca41054ab79a",
        "0e7bd71b61130330313818d257c36a478e118a22f8eb965748907601f39b8afa"
    ],
    "formal/ORProof/PolicyTotal.lean": [
        "2a3d7bc10926caa7696cfe4fe31a42a6cc5ec2906432d03ca75e0b079720ca22",
        "21d15eb86a0ba2e710795f714471dd0690549c35c63a970e1897ab02b78f8064"
    ],
    "formal/queue_proof.py": [
        "9fcb85c81379ccf71cc49b7431b1149af27fba615ccd6f8da2bb7518d7c5c4e4",
        "1b79f9a76fc52c895e55edddb8c5fcee2c59674f2d4ee2f13bfad58f37daf65e"
    ]
}


TABLE_WORK_SOURCES = {
    "formal/ORProof/TableWork.lean": "21a9e087d53e1a9c55fd63e2165444a998ad9a9d30fd3d3b67a1da06558a65bf",
    "formal/table_work.py": "8c9b0ba20aa752b4cd86ad2144a85a88fc90cede88b903baf43e11ca6ad2d5c7"
}
TABLE_WORK_EDITS = {
    "formal/ORProof/Monitor.lean": [
        "5fb47b52f064d6ce15d99fc15768f45de349067ff856db347cd495d9d01482e8",
        "3d1495c81fb597a0761c76c6600cdef9a4c38dfc5d2f06f20b1fcbd48375d123"
    ],
    "formal/selection.py": [
        "37ef67850b384b8a5057fd64a2243070c0c253f0317d082d447e8dfec043886c",
        "917ee72f4539685f529266cf2b9483e937965baa483fb44a16c543d1bd080d6c"
    ],
    "frontends/exact_comparison.py": [
        "7bac371df34d94f7375e22ef8639671efa67f67874198edfaaeb445366ab3361",
        "86429fafc0f20c5dc5904c7cc627ac392729a1560f31e24147f0a11383b53d1e"
    ],
    "tests/test_exact_comparison.py": [
        "8a2d4f888e61e8755a72d8109a7c4d2eb92c6f28c3301918280a9f6b93658acf",
        "14d0524c0ec4e835805da0441d6cb6da338ed2efc2be1962b5323b93c3bcd476"
    ]
}


NEIGHBORHOOD_REVISIONS_SOURCES = {
    "examples/search/neighborhood-edits.json": "b25183e0abf13de5016df051edf638620c5f2bd1b7672e89a3cdd0c94c164a92",
    "formal/ORProof/Neighborhood.lean": "8e9cdabf7ee8535c12570763262b862bc6eb591cad36fcdadb551694e6b2de1d",
    "formal/neighborhood.py": "8275f488ca6e02a15e72f79b7c725bdf4321fcb77980586df1f46fd979b5d8ce",
    "frontends/neighborhood_revisions.py": "df4dd10af5ec1e6948b49b1dfb7fd7176def628a611cfd4cfe79bbd2ffeda490",
    "tests/test_neighborhood_revisions.py": "6a7e0866c4fbc1bd6e6ab46189e2a0032db8ffa93c5fe14f26867f646e4af0f7"
}
NEIGHBORHOOD_REVISIONS_EDITS = {
    "formal/family_parts.py": [
        "53e77d504b2f6dd33c2e93a9028cd071ed43e1708f90eb48f729b0d5014d428b",
        "ee81e57b5fab6747a5205fc0fc007fff62fde35aed4221042bcffa1659f65f0e"
    ],
    "frontends/family_revisions.py": [
        "12c66b6a6d46789370cd5840a6105f99b85acd95a57dc423fb83fd4d6a4f3ae8",
        "09c003dfc52e2e03f26b1c407ecb36dd99cc6d921ba6f5eee07dcab76744029c"
    ]
}


HAMMING_SOURCES = {
    "examples/search/empty-pack.json": "a51819b205be34bac567a5abf3795871842d291be242f47b572af7ed3008681f",
    "examples/search/hamming-edits.json": "dd817586d76bb80c528727d6f9af7e09a8a91b24f8b978c59b15485656dc99a9",
    "examples/search/hamming.json": "1c3f6abc5e8693b93c801c7c20566a1d17416f362bfefd199f977c353f77df19",
    "formal/ORProof/Hamming.lean": "7f2b5b2fcff7c940a0ba20f472ddd7ef902528ea3b5b0d2cdcbbcef062a07084",
    "tests/test_hamming_descent.py": "2cf2075cef2847af43adbfc826bd169825255a1123dbb220a2eb5b0ff5942f50"
}
HAMMING_EDITS = {
    "checks/m2_ledger.json": [
        "e682ad43a1b4b9c2c36bdd2e6ac281bbb210c08ed7b156793ef9168253daf590",
        "b643a846f222f8041f705d18c0ea51b5f24e7790349c04d9132280b2edff37a9"
    ],
    "core/contracts/check.py": [
        "feec04a01e1fa5c7d898ac8dd93d67ca320c8be08d1582f7ff560e5bbffe6d9e",
        "14fa219ead6b4944bbc89c4cb1c689c09b22a245d1f6b6bdb6fcd98dcc1fa54a"
    ],
    "core/search/neighborhood.py": [
        "b2d50fe245eb13f08629b07d0af33d6c0f9ff00b9c2ed0412d91bc020c4ef839",
        "050ef333598c73d358312865b3332931ebb7a98e073bc0922e05f4c12d9a9c5b"
    ],
    "formal/neighborhood.py": [
        "8275f488ca6e02a15e72f79b7c725bdf4321fcb77980586df1f46fd979b5d8ce",
        "d19e9633e8183c21f597bf5797ab187441c9e7f5fe8bfbcb4b68c99fb57424b7"
    ],
    "frontends/neighborhood_revisions.py": [
        "df4dd10af5ec1e6948b49b1dfb7fd7176def628a611cfd4cfe79bbd2ffeda490",
        "5993451667aec4f4331c5f1891dce2bd2313e5e7f9c60a35869e8e9c436b13cc"
    ]
}


PREVIEW_SOURCES = {
    "frontends/demo.py": "e776283d0a844e79b6db6dd6008eb280c8a357de1b2f36d85aa26d2ac2a4b68d",
    "tests/test_demo.py": "ae9ca97463e15e75d06ad57c26de7ca975d36cfffdf1c373d1eeed7c168cab89"
}
PREVIEW_EDITS = {
    "README.md": [
        "31cfd5a25b78cb643ccc32618c8aaa0fa11c642e89d622f8f3cdabc0ebbd44bd",
        "73d0f517197c939334f8f7e931be3a8e8493e6ca2810ee83c0b7f5cca06799d0"
    ]
}


COMPOSE_SOURCES = {
    "frontends/compose.py": "5e6e9c811fd0ff98b22638f0ce440a3ec43a353602f1336a374e86cb7ed49b8e"
}
COMPOSE_EDITS = {
    "README.md": [
        "73d0f517197c939334f8f7e931be3a8e8493e6ca2810ee83c0b7f5cca06799d0",
        "41e2460303c09ddbfdfa02a436a9479f368d566e11b0f252d57002db0250d152"
    ],
    "formal/family_graph.py": [
        "519e0058977670cb40bd522f9217488b7d4d375d6515453dd6d88e21cafc9669",
        "efb2c8060b6326b1fe188c976c08c5f64c4aa825304a7ae1e4fa25239fa57462"
    ],
    "frontends/family_evidence.py": [
        "9aca206a1246062f56fb77bc3379652e7e18df0a6f4317632a010b5f1c22083a",
        "e7d75a7255d9e54c796fc7b53b58e8761d97aa84c3a384e9ce9d3ec5ad374d1c"
    ]
}


LAUNCH_SOURCES = {
    "docs/guides/images/assembly-grid.svg": "aedaa914fbd7f9f9bd241f69b6bd941bb0f853e1d4d2a7ef972a3067fe75a314",
    "frontends/experiment.py": "d2908452b90991cce4518f5660611ba15b52d05e3d6180ae1c919221337208d1"
}
LAUNCH_EDITS = {
    "README.md": [
        "41e2460303c09ddbfdfa02a436a9479f368d566e11b0f252d57002db0250d152",
        "c8ba0f49e4c4e6fba274976a926b48a9c4c5290229a46ed1b8c1d6a09729560f"
    ]
}


SERIES_SOURCES = {
    "frontends/compose_series.py": "fb8c74711a38bbb01f465bb05ab2ccd399441cecd75542f801c2fa387d2c9bf5"
}
SERIES_EDITS = {
    "README.md": [
        "c8ba0f49e4c4e6fba274976a926b48a9c4c5290229a46ed1b8c1d6a09729560f",
        "a2e6e441711f35e9ff1e38a04432d890a5d4f6c313f0ec96288464aab241eb45"
    ],
    "frontends/compose.py": [
        "5e6e9c811fd0ff98b22638f0ce440a3ec43a353602f1336a374e86cb7ed49b8e",
        "9bd99ad166b0d2c707cbffbb1ac58547aeedbe82b647707a537898e32bf9263e"
    ]
}


SESSION_SOURCES = {
    "examples/research/drop.orp": "7695e5102d4c658a1245e1b175dc17c11c1d73ca31e71b818347e7a0650c255d",
    "examples/research/prune.orp": "9df9efec98e8f8d4c01ad43bfe4808ecdc9cc6a7604ecf5a5c5b8e24eb890317",
    "frontends/research_session.py": "9eac2d3bdef62c53440fa0370e43a1b1d2edba32e5ee7158b8dd89dd702ea55c"
}


TRANSFER_SOURCES = {
    "frontends/research_transfer.py": "5da9241baab408c52d1e1b89c6adee9314f8d58b180b74a428f144420d752d7f"
}


HOST_BUDGET_SOURCES = {
    "frontends/research_host.py": "4fe32d970cffce3be9098928ab185c72076c9b3a23d5b7cd4d5ed3fb53d0af3b"
}


M415_PIN = "9d86518f01252dbe1bb4b469d32fe0267728a0a0b43fa62e40dd6e2bdb7bf9f7"
PUBLIC_ENTRY = {
    "orproof/__init__.py": "b85d99729369c89bc4b109f05d1d64b176272e8c777568c8454690830d993161",
    "orproof/__main__.py": "23e2b9339b04cc6c9f176b5f460ff04f268954f03803defbbb3823df5afa9cec",
    "orproof/driver.py": "b86368f1f943f3ca5933be5442cbd76dae14de573f0fb56e9239c8514eaadc62",
    "orproof/inline.py": "ae74ba7de3887937f9dd8ed5f62af754cfb4df1cb692835893bb9e59a6b9ce2e",
    "orproof/language.py": "c2af2a225a181c64bdc4f1347f06b1eb5c806098f9a90e6cbc12db3b401aae2a"
}

U123_PIN = "7942898f09d8ce01c055daad8a43e352d67d7f413b01d310ad8f51848dd46078"
INTEGER_FRONTEND = {
    "orproof/__main__.py": "7f5887d4aa1cc364f909af6722e8e32e17393fd07e8f9ce1049a510125f57812",
    "orproof/driver.py": "70095717684df822b88293ccbbb3d2aa98cc650edf6c0e92c39954cfb79588c3",
    "orproof/integer.py": "8307b8bca0fe858a08e8062f30d14f2da7e8d35edbe1e6714ff5f699fe5a80e2",
    "orproof/solver.py": "d21e5d4dcd8fd4fa327bf0d78d22fec99159afc81c1033e643e7ba702a6be0a5",
    "orproof/transfer.py": "eae21b587b4f7ba7bfaa72af997c5d56b8f23ca93422158964965a32dd3ee4b6"
}

U456_PIN = "dc204ef5f1485eb320ceb57d144bd7438fcb5527767f2ee26d40dc6751283c3a"
FAMILY_FRONTEND = {
    "orproof/driver.py": "03d961f6445aa67da464b84284c4ac1e09c67f28ee77242e9ce2cfd5f22757d3",
    "orproof/family.py": "53ec0000c5575ed1071d282b24b830cf68a14cfb0374d5df13849a0ee43a84fc",
    "orproof/feedback.py": "68dbbd46c1e8336461f9630799863914d6c954bef911208e70744e791eadc352",
    "orproof/language.py": "458afd4003c181cbdf9f2fc00f470ba8b2f84818ff22a5aa9a0bd35d0012e445"
}

U789_PIN = "284d240d84c4f38bcff044931919cc0f116404111a370b94655fc012e3ec2338"
COST_FRONTEND = {
    "library/p7/BinaryRows.lean": "17204cd72f794981056caa3b70acb21f96cd8a9e3179faa47802cc8c18c310a7",
    "orproof/binary.py": "63c09c6f088d2ef51b2a37c0ba738a5c026c5e857fbaba80892b1c708e3ee009",
    "orproof/cost.py": "5f5190068157bcee909d51d4698aa4da4cb433c68314b9d3f53bd3ea518e7bbd",
    "orproof/driver.py": "089ee5dd46352c459580a2f03690ea3b0e59997e27ea7e775507f27ae3fbb9e4",
    "orproof/family.py": "25dd0e16650b7e2ff24594ac90ca4f33641e8d2afda3de8c9f2781a0ee9955e3",
    "orproof/integer.py": "d5b708bfd1b64b2168c4f8502afdcb03b08bd1324ce01a50ba9a4672641c3f5a"
}

ENGINEERING, _ = read_report(Path(__file__).with_name("engineering.json"))


def engineering_inventory(files, target="u1012"):
    """Reverse reviewed deltas only, including when given the full checkout inventory."""
    previous = dict(files)
    pin = CURRENT
    for key, row in reversed(list(ENGINEERING.items())):
        require(pin == row["after"], "/history/"+key, "incorrect successor")
        for name, (before, after) in row["delta"].items():
            require(previous.pop(name, None) == after, "/history/"+name, "changed source")
            if before is not None:
                previous[name] = before
        pin = row["before"]
        if key == target:
            return previous
    raise ValueError("missing historical baseline")


def u789_inventory(files):
    previous = engineering_inventory(files)
    for name,digest in COST_FRONTEND.items():
        require(previous.pop(name,None)==digest,"/cost/"+name,"changed cost frontend")
    for name in ("orproof/driver.py","orproof/family.py"):
        previous[name] = FAMILY_FRONTEND[name]
    previous["orproof/integer.py"] = INTEGER_FRONTEND["orproof/integer.py"]
    return previous


def u456_inventory(files):
    previous = u789_inventory(files)
    for name,digest in FAMILY_FRONTEND.items():
        require(previous.pop(name,None)==digest,"/family/"+name,"changed proof frontend")
    previous["orproof/driver.py"] = INTEGER_FRONTEND["orproof/driver.py"]
    previous["orproof/language.py"] = PUBLIC_ENTRY["orproof/language.py"]
    return previous


def u123_inventory(files):
    previous = u456_inventory(files)
    for name,digest in INTEGER_FRONTEND.items():
        require(previous.pop(name,None)==digest,"/integer/"+name,"changed integer frontend")
        if name in PUBLIC_ENTRY:
            previous[name] = PUBLIC_ENTRY[name]
    return previous


def m415_inventory(files):
    previous = u123_inventory(files)
    for name, digest in PUBLIC_ENTRY.items():
        require(previous.pop(name,None)==digest,"/entry/"+name,"changed public entry")
    return previous


def m414_inventory(files):
    previous = m415_inventory(files)
    require(previous.get("AGENTS.md") == "3710aabc1c3affc1bddb7562b9f25de49ccf338c26ca967f6099e2b26bd9bfb1",
            "/handoff/AGENTS.md", "changed development principles")
    previous["AGENTS.md"] = "ea0f2e32e54f259223ad7339185354813cfae74e679ea3fac4408abc3a68dcde"
    return previous


def m3_host_inventory(files):
    previous = m414_inventory(files)
    name = "tests/test_backend_gate.py"
    require(previous.get(name) == "b20c0d0c2ef821e360b3f900f4b60cd9c904a0462eefcfe4d6c228990684293f",
            "/session/"+name, "changed proposal audit")
    previous[name] = "593fadac63bd822df0a0f43268adb4b74f4ba9f310d05cd81ac4ea7c8189a68e"
    return previous


def m3_transfer_inventory(files):
    previous = m3_host_inventory(files)
    for name, current in HOST_BUDGET_SOURCES.items():
        require(previous.pop(name, None) == current, "/session/"+name, "missing or changed session source")
    return previous


def m3_cover_inventory(files):
    previous = m3_transfer_inventory(files)
    for name, current in TRANSFER_SOURCES.items():
        require(previous.pop(name, None) == current, "/session/"+name, "missing or changed session source")
    return previous


def series_inventory(files):
    previous = m3_cover_inventory(files)
    for name, current in SESSION_SOURCES.items():
        require(previous.pop(name, None) == current, "/session/"+name, "missing or changed session source")
    return previous


def launch_inventory(files):
    previous = series_inventory(files)
    for name, current in SERIES_SOURCES.items():
        require(previous.pop(name, None) == current, "/series/"+name, "missing or changed release source")
    for name, (old, current) in SERIES_EDITS.items():
        require(previous.get(name) == current, "/series/"+name, "unreviewed release change")
        previous[name] = old
    return previous


def compose_inventory(files):
    previous = launch_inventory(files)
    for name, current in LAUNCH_SOURCES.items():
        require(previous.pop(name, None) == current, "/launch/"+name, "missing or changed release source")
    for name, (old, current) in LAUNCH_EDITS.items():
        require(previous.get(name) == current, "/launch/"+name, "unreviewed release change")
        previous[name] = old
    return previous


def preview_inventory(files):
    previous = compose_inventory(files)
    for name, current in COMPOSE_SOURCES.items():
        require(previous.pop(name, None) == current, "/compose/"+name, "missing or changed composition source")
    for name, (old, current) in COMPOSE_EDITS.items():
        require(previous.get(name) == current, "/compose/"+name, "unreviewed composition change")
        previous[name] = old
    return previous


def hamming_inventory(files):
    previous = preview_inventory(files)
    for name, current in PREVIEW_SOURCES.items():
        require(previous.pop(name, None) == current, "/preview/"+name, "missing or changed demo source")
    for name, (old, current) in PREVIEW_EDITS.items():
        require(previous.get(name) == current, "/preview/"+name, "unreviewed preview change")
        previous[name] = old
    return previous


def queue_exec_inventory(files):
    previous = hamming_inventory(files)
    for name, current in HAMMING_SOURCES.items():
        require(previous.pop(name, None) == current, "/hamming/"+name, "missing or changed neighborhood source")
    for name, (old, current) in HAMMING_EDITS.items():
        require(previous.get(name) == current, "/hamming/"+name, "unreviewed neighborhood change")
        previous[name] = old
    return previous


QUEUE_EXEC_SOURCES = {
    "formal/ORProof/QueueExec.lean": "04d15cad031bef0be4ec9f300186918be109430cdc633d304a6a73b40d9f72bb",
    "tests/test_queue_exec.py": "66a3c57944a43380aaf38874b9c2166fe2cee9d33b4bb3857fe0bedd433d81b2"
}
QUEUE_EXEC_EDITS = {
    "checks/m2_ledger.json": [
        "a799fc5e3ba2df334eee7bdfd8371ab3161e2482cc2023ee84870c4936d26927",
        "e682ad43a1b4b9c2c36bdd2e6ac281bbb210c08ed7b156793ef9168253daf590"
    ],
    "formal/ORProof/Policy.lean": [
        "0e7bd71b61130330313818d257c36a478e118a22f8eb965748907601f39b8afa",
        "80763d2feb38716ff98a50f41c4d8e2b1b6fb0b8f543d64e668e680d0f1f4026"
    ],
    "formal/ORProof/QueueSource.lean": [
        "b1992b31e5754f47d365b2c536a94176c6b994303922f220aeb0fcf4148a0933",
        "e2be469ece0912c0bdba31adbdf438e265993985d6b2d90083c39b1877a31969"
    ],
    "formal/ORProof/Selection.lean": [
        "9cdc59e3256bd6d5f188c11139c60c57200ae087835b9242d28ad6ff36544d37",
        "d0f513ab69bc6865dba211c6926fb3a5e10d6968dd2cdebe066bd039106fdbaa"
    ],
    "formal/queue_proof.py": [
        "1b79f9a76fc52c895e55edddb8c5fcee2c59674f2d4ee2f13bfad58f37daf65e",
        "834733d5bd6a2bdef7b4f019caeee930708f396b256fc8d69a0c1244925994f0"
    ],
    "formal/selection.py": [
        "564c11cee3c730ac60d33a533b3979c90c61276f0014487312455aeb6a3d1895",
        "8f2a1985733a94c5a08a2eca66dc98b293f0c3f13323a74ab2c8a0f08000ea29"
    ],
    "frontends/exact_comparison.py": [
        "8298d0a2039ab97191ece7996f0c1d27e181fae1b78d6ad9f4a4ab7a05b3dd6b",
        "477166980528585b5f44a124cc5d586752c36d4f8512c1536aefa8e5e97d6e75"
    ],
    "tests/test_exact_comparison.py": [
        "245c0858825570d8dec508b3ac7598d27cc8d17f59b2facb475d8c6f0d9e1180",
        "a6b0ac301f12e645a42d95e81fcab26c3d5e5c36e8c3f8f99eac4dd8324e03c9"
    ],
    "tests/test_queue_work.py": [
        "1cb2d3b82a4666d0335491061a5bcca584c7e7c984e8a7c4c10f117a475bcb81",
        "c1720a9612b54abcae421aefea4a71c9d22df236707c341eaea1513ba9e9afbc"
    ]
}


def replacement_inventory(files):
    previous = queue_exec_inventory(files)
    for name, current in QUEUE_EXEC_SOURCES.items():
        require(previous.pop(name, None) == current, "/queue_exec/"+name, "missing or changed queue source")
    for name, (old, current) in QUEUE_EXEC_EDITS.items():
        require(previous.get(name) == current, "/queue_exec/"+name, "unreviewed execution change")
        previous[name] = old
    return previous


REPLACEMENT_EDITS = {
    "checks/m2_ledger.json": [
        "81134c716496e56705d2cb1619f0ac9fbd66f6b35348a7802aeabe4e6a4f65c2",
        "a799fc5e3ba2df334eee7bdfd8371ab3161e2482cc2023ee84870c4936d26927"
    ],
    "formal/ORProof/Selection.lean": [
        "765c1245df7b9610dc0a25916f819705b842281ba18b8d56ec3fb4691215cf5d",
        "9cdc59e3256bd6d5f188c11139c60c57200ae087835b9242d28ad6ff36544d37"
    ],
    "formal/changes.py": [
        "97c2a00b2021637612027025d497974cbc7075c0fd9996820ba539b92b961f13",
        "fc06a44eca5d8d402cf90965ee00049ee2863f229f995f69ff930ed734e11e2c"
    ],
    "formal/family_graph.py": [
        "836a4fb6fbaab0d5353b85c86948a2a647e7227d4a63c5ad1a38b81a49326cf9",
        "519e0058977670cb40bd522f9217488b7d4d375d6515453dd6d88e21cafc9669"
    ],
    "formal/selection.py": [
        "31613614a8ac60e0c9319ed658c6b970f864d0e6e9bb043500fa126e5b90ea8c",
        "564c11cee3c730ac60d33a533b3979c90c61276f0014487312455aeb6a3d1895"
    ],
    "frontends/exact_comparison.py": [
        "d4fc6dc7e55b77ea2c130141e2860dc8a4a473e52b5a3291145c9845a5bbfba4",
        "8298d0a2039ab97191ece7996f0c1d27e181fae1b78d6ad9f4a4ab7a05b3dd6b"
    ],
    "tests/test_exact_comparison.py": [
        "dd7f8b99853e4fafc73d73e32ba465f71720ea598258e268fcc2d60bd2fdb447",
        "245c0858825570d8dec508b3ac7598d27cc8d17f59b2facb475d8c6f0d9e1180"
    ]
}


def queue_source_inventory(files):
    previous = replacement_inventory(files)
    for name, (old, current) in REPLACEMENT_EDITS.items():
        require(previous.get(name) == current, "/replacement/"+name, "unreviewed source correspondence")
        previous[name] = old
    return previous


QUEUE_SOURCE_SOURCES = {
    "formal/ORProof/QueueSource.lean": "b1992b31e5754f47d365b2c536a94176c6b994303922f220aeb0fcf4148a0933"
}
QUEUE_SOURCE_EDITS = {
    "checks/m2_ledger.json": [
        "d80e65545f6ecf4c648784863a763090296dc1ecec20f67e0a9fd71847e7bf66",
        "81134c716496e56705d2cb1619f0ac9fbd66f6b35348a7802aeabe4e6a4f65c2"
    ],
    "formal/ORProof/FamilySource.lean": [
        "1cb1187b0dde92a657b40c01e0c47885f6f625bc1c0393ba6a34f1d32de27806",
        "506ae3edc3cc7001faaaaebfcb4622915e0613d4ef767b76c2d15839521778a2"
    ],
    "formal/selection.py": [
        "917ee72f4539685f529266cf2b9483e937965baa483fb44a16c543d1bd080d6c",
        "31613614a8ac60e0c9319ed658c6b970f864d0e6e9bb043500fa126e5b90ea8c"
    ],
    "frontends/exact_comparison.py": [
        "86429fafc0f20c5dc5904c7cc627ac392729a1560f31e24147f0a11383b53d1e",
        "d4fc6dc7e55b77ea2c130141e2860dc8a4a473e52b5a3291145c9845a5bbfba4"
    ],
    "tests/test_exact_comparison.py": [
        "14d0524c0ec4e835805da0441d6cb6da338ed2efc2be1962b5323b93c3bcd476",
        "dd7f8b99853e4fafc73d73e32ba465f71720ea598258e268fcc2d60bd2fdb447"
    ]
}


def replay_tests_inventory(files):
    previous = queue_source_inventory(files)
    for name, current in QUEUE_SOURCE_SOURCES.items():
        require(previous.pop(name, None) == current, "/queue_source/"+name, "missing or changed queue source")
    for name, (old, current) in QUEUE_SOURCE_EDITS.items():
        require(previous.get(name) == current, "/queue_source/"+name, "unreviewed source correspondence")
        previous[name] = old
    return previous


REPLAY_TEST_EDITS = {
    "tests/test_family_reuse.py": [
        "ee15ce839b4317be097b8e0aac2f0b5994f69257ddec2bb35d6799ed06fe970f",
        "4b52aad3422fea25ac5866add563afcbaf612db7e2dd85edfd1cbe037ba50146"
    ],
    "tests/test_backend_gate.py": [
        "0152d3130cd7aa7cc2d5c0e803b31fd4cf42e2533043319303ddbb0817936bd8",
        "593fadac63bd822df0a0f43268adb4b74f4ba9f310d05cd81ac4ea7c8189a68e"
    ]
}


def array_facts_inventory(files):
    previous = replay_tests_inventory(files)
    for name, (old, current) in REPLAY_TEST_EDITS.items():
        require(previous.get(name) == current, "/replay_tests/"+name, "unreviewed proof test")
        previous[name] = old
    return previous


ARRAY_FACTS_SOURCES = {
    "formal/ORProof/GridFacts.lean": "4f856a63d8fa13babc64e672dbfbc90acb20d8bbbbc86865ecc8b6d24121fbb1",
    "formal/array_facts.py": "1325828cd79e9e658efe0131fc281979e847eb5c709fb6fc3973c110de9d8cb8",
    "tests/test_array_facts.py": "b218de5c47cc0fbe1d8cc2ce1b61e0ea2d268a7557cbed4f3b36f6c998409bf5"
}
ARRAY_FACTS_EDITS = {
    "checks/m2_ledger.json": [
        "41e48223c5e7e3f74cdb45499fc448eba1305788774810222b73f986557d1975",
        "d80e65545f6ecf4c648784863a763090296dc1ecec20f67e0a9fd71847e7bf66"
    ],
    "checks/m2_ledger.py": [
        "6fa16a724afd8998a2664c8f6120105d5ab568925ef0441dad01abd3ed0f52b0",
        "7a25c0b03c70198fae1b5a9d999dcc6a8f613e3f5a555d4b95a5aa1b60bb3f63"
    ],
    "formal/local_proofs.py": [
        "d79e0b803d6f2faaa2f6ce851a2aa29feaa709822d6cf22d8fd95eb20022e48f",
        "e86009c5d6187448e4bc598041fbef4bd7d06f244a115eab010d2a3fa24a3257"
    ],
    "formal/revision.py": [
        "152e6eb56fe33831616247734edb0510a027aadc4c9c511ab8acfe6b63bd5502",
        "de9093a3e3905a558de50f6fa80b51096f6cb5f81c49943ffc178999ccfde8ef"
    ],
    "frontends/family_evidence.py": [
        "98bb0a16f5d1abdb306675a269729dc8463a22ee6839e85fe471469aa9d2fffe",
        "9aca206a1246062f56fb77bc3379652e7e18df0a6f4317632a010b5f1c22083a"
    ],
    "frontends/task.py": [
        "44bac75ef8027d815f0d7bc47261c82bf81d182768266b55d47b6b25dfb0c804",
        "6d00d3c6e2952c604ffdb8c49d6e0cc2d4595e693cb1f23cf1877f021a9b76a7"
    ]
}

def local_ranges_inventory(files):
    previous = array_facts_inventory(files)
    for name, expected in ARRAY_FACTS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/array_facts/"+name, "missing or changed array proof source")
    for name, (old, current) in ARRAY_FACTS_EDITS.items():
        require(previous.get(name) == current, "/array_facts/"+name, "unreviewed array proof change")
        previous[name] = old
    return previous


LOCAL_RANGES_SOURCES = {
    "formal/ORProof/LocalRange.lean": "6ee25de4ddd687b7d1c040fd7996c4527808423abee2b686915133aeaaa5034d",
    "tests/test_local_ranges.py": "75db45ceb1016765c5283e3a3f2cad5bab68a5143d62d7a7b44e9bafa79e3bef"
}
LOCAL_RANGES_EDITS = {
    "formal/local_goals.py": [
        "ef0815c8773fe83712dafdb19651754928e084ab457b2a2290ea485af9b48f73",
        "d76d4800f8734fdedc1c3c127dc2eaa5bada501f6ca2df607c26534ca2657287"
    ],
    "formal/local_proofs.py": [
        "8cfa84cbf95af2cc8055c2b8b346692584bd79e475aae77611bd1270862b133b",
        "d79e0b803d6f2faaa2f6ce851a2aa29feaa709822d6cf22d8fd95eb20022e48f"
    ],
    "frontends/family_evidence.py": [
        "566a98b714a87a3129a13994ea4bfa372100f76ab158d8830e6ceed03e6a6ea7",
        "98bb0a16f5d1abdb306675a269729dc8463a22ee6839e85fe471469aa9d2fffe"
    ]
}

def family_reuse_inventory(files):
    previous = local_ranges_inventory(files)
    for name, expected in LOCAL_RANGES_SOURCES.items():
        require(previous.pop(name, None) == expected, "/local_ranges/"+name, "missing or changed local range source")
    for name, (old, current) in LOCAL_RANGES_EDITS.items():
        require(previous.get(name) == current, "/local_ranges/"+name, "unreviewed local range change")
        previous[name] = old
    return previous


FAMILY_REUSE_SOURCES = {
    "formal/family_reuse.py": "8ed5ef9867383e10dad1a4a60d1e731d9a8ec466db9ac611b53d70567d3ef633",
    "tests/test_family_reuse.py": "ee15ce839b4317be097b8e0aac2f0b5994f69257ddec2bb35d6799ed06fe970f"
}
FAMILY_REUSE_EDITS = {
    "formal/family_graph.py": [
        "fdb35a4e008e39482daeb2976a09ab29348efc42ab71347dbfb32630bbb05df1",
        "836a4fb6fbaab0d5353b85c86948a2a647e7227d4a63c5ad1a38b81a49326cf9"
    ],
    "frontends/family_evidence.py": [
        "25a3474ee3d8e372aff8e66cd702e51a388cb4f9feb52dedcd7813d99b91a0c4",
        "566a98b714a87a3129a13994ea4bfa372100f76ab158d8830e6ceed03e6a6ea7"
    ]
}

def indirect_goals_inventory(files):
    previous = family_reuse_inventory(files)
    for name, expected in FAMILY_REUSE_SOURCES.items():
        require(previous.pop(name, None) == expected, "/family_reuse/"+name, "missing or changed family reuse source")
    for name, (old, current) in FAMILY_REUSE_EDITS.items():
        require(previous.get(name) == current, "/family_reuse/"+name, "unreviewed family reuse change")
        previous[name] = old
    return previous


INDIRECT_GOALS_SOURCES = {
    "tests/test_indirect_goal.py": "3466c942edeb2e77dd8597ef4e2ccd7de8ba12926d81c74d951e5073df28710a"
}
INDIRECT_GOALS_EDITS = {
    "formal/ORProof/FamilySource.lean": [
        "7d326193f2f158c40365b9bc1e411d729bd6d6c2500a94206fd33773f0273d24",
        "1cb1187b0dde92a657b40c01e0c47885f6f625bc1c0393ba6a34f1d32de27806"
    ],
    "formal/family_goal.py": [
        "6a6f1f679dbfdc1cbcbfef759cf7e3c117a5ebaf4eeb7efa9f27eb268e6b451c",
        "91b212ed533aa408cb7e33f4a55acb7f1d5d7a4a52af6420c81a0524b8364661"
    ]
}

def branch_goals_inventory(files):
    previous = indirect_goals_inventory(files)
    for name, expected in INDIRECT_GOALS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/indirect_goals/"+name, "missing or changed indirect goal source")
    for name, (old, current) in INDIRECT_GOALS_EDITS.items():
        require(previous.get(name) == current, "/indirect_goals/"+name, "unreviewed indirect goal change")
        previous[name] = old
    return previous


BRANCH_GOALS_SOURCES = {
    "tests/test_branch_goal.py": "73165b3ff590d03d684f036a2b17cbf6e177bedf0e847ae6fce34e1e913874d7"
}
BRANCH_GOALS_EDITS = {
    "formal/ORProof/FamilySource.lean": [
        "59c6aeddcd9d497981f8d66d77ce2a1f2f792f9606b60062c3f0aad62eeb65dd",
        "7d326193f2f158c40365b9bc1e411d729bd6d6c2500a94206fd33773f0273d24"
    ],
    "formal/family_goal.py": [
        "93902391a6edd88786d55f0e01956745fe53b51b54a9f5eaa1aaab2a22578b2d",
        "6a6f1f679dbfdc1cbcbfef759cf7e3c117a5ebaf4eeb7efa9f27eb268e6b451c"
    ],
    "formal/family_graph.py": [
        "175a957cf7c9a548a1db05f1cf7753b392072a7c3382344f761f3462f1f92f01",
        "fdb35a4e008e39482daeb2976a09ab29348efc42ab71347dbfb32630bbb05df1"
    ]
}

def stack_aggregates_inventory(files):
    previous = branch_goals_inventory(files)
    for name, expected in BRANCH_GOALS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/branch_goals/"+name, "missing or changed branch goal source")
    for name, (old, current) in BRANCH_GOALS_EDITS.items():
        require(previous.get(name) == current, "/branch_goals/"+name, "unreviewed branch goal change")
        previous[name] = old
    return previous


STACK_AGGREGATES_SOURCES = {
    "tests/test_stack_aggregates.py": "53e513699ad3b1c42995e1392b521457cea10b6195fd5c2954f15a0b2cd72d95"
}
STACK_AGGREGATES_EDITS = {
    "formal/ORProof/StackMachine.lean": [
        "ed7ad23afc6098153539c5b164dd773098aa5c6b2c6d3e455ee8b9238498b431",
        "4504b1df2c634912a50cf0eb6b74fb3f52a175d8e5a6a2b9391116ebbadce128"
    ],
    "formal/ORProof/StackDecode.lean": [
        "9de555b9a729ad697bba3e77ab40e5efb79a1f110e9471c6308191d3de4c7ccc",
        "0523cd55dbfc63e86d8597ef419707d1d70997e4659bc7effeff4e2f4b4ab835"
    ],
    "formal/stack_machine.py": [
        "f723971e20a7d0a69ae3d3563a572e0fc20414bb9bc9f284997b70df43763c2b",
        "d621f14a73e283b482024d1161a29a82966b3383130ecd54b8d0ea074991afea"
    ]
}

def ratio_goals_inventory(files):
    previous = stack_aggregates_inventory(files)
    for name, expected in STACK_AGGREGATES_SOURCES.items():
        require(previous.pop(name, None) == expected, "/stack_aggregates/"+name, "missing or changed aggregate source")
    for name, (old, current) in STACK_AGGREGATES_EDITS.items():
        require(previous.get(name) == current, "/stack_aggregates/"+name, "unreviewed stack aggregate change")
        previous[name] = old
    return previous


RATIO_GOALS_SOURCES = {
    "tests/test_family_ratio.py": "f64f8914eecf5944b25f693036e73060d922636860949beb4bae1b432e6dd60c"
}
RATIO_GOALS_EDITS = {
    "checks/m2_ledger.json": [
        "8f788ef86a494d877ece9ba810bbf0656b24b2bcefe25933afc3c79760354352",
        "41e48223c5e7e3f74cdb45499fc448eba1305788774810222b73f986557d1975"
    ],
    "formal/family_graph.py": [
        "38ec986315188c224c7f9fbdc9174e33e137e68f0630266a8931aa3319451d19",
        "175a957cf7c9a548a1db05f1cf7753b392072a7c3382344f761f3462f1f92f01"
    ],
    "frontends/family_evidence.py": [
        "3f5c02f5632dbc4a3dc55796f71de66d14ccd2cc1f812562afc36cd3cb5ca4bb",
        "25a3474ee3d8e372aff8e66cd702e51a388cb4f9feb52dedcd7813d99b91a0c4"
    ],
    "formal/ORProof/FamilySource.lean": [
        "2d78f75d6230e0d7d795a7a5f14e270c8e855a7c258aab54f74fddf4714eef1c",
        "59c6aeddcd9d497981f8d66d77ce2a1f2f792f9606b60062c3f0aad62eeb65dd"
    ],
    "formal/family_goal.py": [
        "2ca84558281f3040bede9e23663119bad6c2b6be4f59975135a03c695ccc3495",
        "93902391a6edd88786d55f0e01956745fe53b51b54a9f5eaa1aaab2a22578b2d"
    ]
}


def source_goals_inventory(files):
    previous = ratio_goals_inventory(files)
    for name, expected in RATIO_GOALS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/ratio_goals/"+name, "missing or changed ratio goals source")
    for name, (old, current) in RATIO_GOALS_EDITS.items():
        require(previous.get(name) == current, "/ratio_goals/"+name, "unreviewed ratio goals change")
        previous[name] = old
    return previous


SOURCE_GOALS_SOURCES = {
    "formal/ORProof/FamilySource.lean": "2d78f75d6230e0d7d795a7a5f14e270c8e855a7c258aab54f74fddf4714eef1c",
    "formal/family_goal.py": "2ca84558281f3040bede9e23663119bad6c2b6be4f59975135a03c695ccc3495",
    "tests/test_family_goal.py": "09e4961fca4c4e53402d26404f04681a99a5fdd3ab7e5383a581b2ff68047560"
}
SOURCE_GOALS_EDITS = {
    "checks/m2_ledger.json": [
        "c416174dcdd1e25a2457d5db18d53e4ec35dacbdf0c54b3768730e00fe14f682",
        "8f788ef86a494d877ece9ba810bbf0656b24b2bcefe25933afc3c79760354352"
    ],
    "formal/family_graph.py": [
        "db482f8b09612de01fc17826a162b25b221cf9781b670fb7394f369284a8c2da",
        "38ec986315188c224c7f9fbdc9174e33e137e68f0630266a8931aa3319451d19"
    ],
    "frontends/family_evidence.py": [
        "feab9eff15477c30284d372ceed69e1b7280fa4a81f1646fc4dda4d94ca6cfac",
        "3f5c02f5632dbc4a3dc55796f71de66d14ccd2cc1f812562afc36cd3cb5ca4bb"
    ],
    "tests/test_family_graph.py": [
        "7b0592784f749ff935f7ab204fc283c019e0ae48d10c79b0fde28d22405dadc7",
        "4b29df994f9b1080cd994d9d527165e62bd27710c2fddc8fc591f9058a903874"
    ]
}


def family_graph_inventory(files):
    previous = source_goals_inventory(files)
    for name, expected in SOURCE_GOALS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/source_goals/"+name, "missing or changed source goals source")
    for name, (old, current) in SOURCE_GOALS_EDITS.items():
        require(previous.get(name) == current, "/source_goals/"+name, "unreviewed source goals change")
        previous[name] = old
    return previous


FAMILY_GRAPH_SOURCES = {
    "formal/ORProof/FamilyAudit.lean": "7a0412a69f7f8a3f750673d77c1494da0a40557f22b19a336178f9544ee391d5",
    "formal/family_graph.py": "db482f8b09612de01fc17826a162b25b221cf9781b670fb7394f369284a8c2da",
    "frontends/family_evidence.py": "feab9eff15477c30284d372ceed69e1b7280fa4a81f1646fc4dda4d94ca6cfac",
    "tests/test_family_graph.py": "7b0592784f749ff935f7ab204fc283c019e0ae48d10c79b0fde28d22405dadc7"
}
FAMILY_GRAPH_EDITS = {
    "checks/m2_ledger.json": [
        "1403eff4b41692400c3ae7e3c457eb008b31879e42e3e52f255676bc0c1ab308",
        "c416174dcdd1e25a2457d5db18d53e4ec35dacbdf0c54b3768730e00fe14f682"
    ],
    "checks/m2_ledger.py": [
        "44f9690e4e70aeb8183f6dd05f99ed691b0f0e72ac046827f9bb84873ed7c3b9",
        "6fa16a724afd8998a2664c8f6120105d5ab568925ef0441dad01abd3ed0f52b0"
    ]
}


def m2_ledger_inventory(files):
    previous = family_graph_inventory(files)
    for name, expected in FAMILY_GRAPH_SOURCES.items():
        require(previous.pop(name, None) == expected, "/family_graph/"+name, "missing or changed family graph source")
    for name, (old, current) in FAMILY_GRAPH_EDITS.items():
        require(previous.get(name) == current, "/family_graph/"+name, "unreviewed family graph change")
        previous[name] = old
    return previous


M2_LEDGER_SOURCES = {
    "checks/m2_ledger.json": "1403eff4b41692400c3ae7e3c457eb008b31879e42e3e52f255676bc0c1ab308",
    "checks/m2_ledger.py": "44f9690e4e70aeb8183f6dd05f99ed691b0f0e72ac046827f9bb84873ed7c3b9",
    "tests/test_m2_ledger.py": "39426c78eadfd48defc1e112cf4b5427669e86c32f44b3315c9ac96ffde344b8"
}
M2_LEDGER_EDITS = {}


def neighborhood_revisions_inventory(files):
    previous = m2_ledger_inventory(files)
    for name, expected in M2_LEDGER_SOURCES.items():
        require(previous.pop(name, None) == expected, "/m2_ledger/"+name, "missing or changed m2_ledger source")
    for name, (old, current) in M2_LEDGER_EDITS.items():
        require(previous.get(name) == current, "/m2_ledger/"+name, "unreviewed m2_ledger change")
        previous[name] = old
    return previous


def table_work_inventory(files):
    previous = neighborhood_revisions_inventory(files)
    for name, expected in NEIGHBORHOOD_REVISIONS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/neighborhood_revisions/"+name, "missing or changed neighborhood_revisions source")
    for name, (old, current) in NEIGHBORHOOD_REVISIONS_EDITS.items():
        require(previous.get(name) == current, "/neighborhood_revisions/"+name, "unreviewed neighborhood_revisions change")
        previous[name] = old
    return previous


def exact_comparison_inventory(files):
    previous = table_work_inventory(files)
    for name, expected in TABLE_WORK_SOURCES.items():
        require(previous.pop(name, None) == expected, "/table_work/"+name, "missing or changed table_work source")
    for name, (old, current) in TABLE_WORK_EDITS.items():
        require(previous.get(name) == current, "/table_work/"+name, "unreviewed table_work change")
        previous[name] = old
    return previous


def family_revisions_inventory(files):
    previous = exact_comparison_inventory(files)
    for name, expected in EXACT_COMPARISON_SOURCES.items():
        require(previous.pop(name, None) == expected, "/exact_comparison/"+name, "missing or changed exact_comparison source")
    for name, (old, current) in EXACT_COMPARISON_EDITS.items():
        require(previous.get(name) == current, "/exact_comparison/"+name, "unreviewed exact_comparison change")
        previous[name] = old
    return previous


def stack_refinement_inventory(files):
    previous = family_revisions_inventory(files)
    for name, expected in FAMILY_REVISIONS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/family_revisions/"+name, "missing or changed family_revisions source")
    for name, (old, current) in FAMILY_REVISIONS_EDITS.items():
        require(previous.get(name) == current, "/family_revisions/"+name, "unreviewed family_revisions change")
        previous[name] = old
    return previous


def prefix_comparison_inventory(files):
    previous = stack_refinement_inventory(files)
    for name, expected in STACK_REFINEMENT_SOURCES.items():
        require(previous.pop(name, None) == expected, "/stack_refinement/"+name, "missing or changed stack_refinement source")
    for name, (old, current) in STACK_REFINEMENT_EDITS.items():
        require(previous.get(name) == current, "/stack_refinement/"+name, "unreviewed stack_refinement change")
        previous[name] = old
    return previous


def vector_fold_inventory(files):
    previous = prefix_comparison_inventory(files)
    for name, expected in PREFIX_COMPARISON_SOURCES.items():
        require(previous.pop(name, None) == expected, "/prefix_comparison/"+name, "missing or changed prefix_comparison source")
    for name, (old, current) in PREFIX_COMPARISON_EDITS.items():
        require(previous.get(name) == current, "/prefix_comparison/"+name, "unreviewed prefix_comparison change")
        previous[name] = old
    return previous


def family_cost_inventory(files):
    previous = vector_fold_inventory(files)
    for name, expected in VECTOR_FOLD_SOURCES.items():
        require(previous.pop(name, None) == expected, "/vector_fold/"+name, "missing or changed vector_fold source")
    for name, (old, current) in VECTOR_FOLD_EDITS.items():
        require(previous.get(name) == current, "/vector_fold/"+name, "unreviewed vector_fold change")
        previous[name] = old
    return previous


def stack_paths_inventory(files):
    previous = family_cost_inventory(files)
    for name, expected in FAMILY_COST_SOURCES.items():
        require(previous.pop(name, None) == expected, "/family_cost/"+name, "missing or changed family_cost source")
    for name, (old, current) in FAMILY_COST_EDITS.items():
        require(previous.get(name) == current, "/family_cost/"+name, "unreviewed family_cost change")
        previous[name] = old
    return previous


def stack_execution_inventory(files):
    previous = stack_paths_inventory(files)
    for name, expected in STACK_PATHS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/stack_paths/"+name, "missing or changed stack_paths source")
    for name, (old, current) in STACK_PATHS_EDITS.items():
        require(previous.get(name) == current, "/stack_paths/"+name, "unreviewed stack_paths change")
        previous[name] = old
    return previous


def path_execution_inventory(files):
    previous = stack_execution_inventory(files)
    for name, expected in STACK_EXECUTION_SOURCES.items():
        require(previous.pop(name, None) == expected, "/stack_execution/"+name, "missing or changed stack_execution source")
    for name, (old, current) in STACK_EXECUTION_EDITS.items():
        require(previous.get(name) == current, "/stack_execution/"+name, "unreviewed stack_execution change")
        previous[name] = old
    return previous


def observation_timing_inventory(files):
    previous = path_execution_inventory(files)
    for name, expected in PATH_EXECUTION_SOURCES.items():
        require(previous.pop(name, None) == expected, "/path_execution/"+name, "missing or changed path_execution source")
    for name, (old, current) in PATH_EXECUTION_EDITS.items():
        require(previous.get(name) == current, "/path_execution/"+name, "unreviewed path_execution change")
        previous[name] = old
    return previous


def benders_inventory(files):
    previous = observation_timing_inventory(files)
    for name, expected in OBSERVATION_TIMING_SOURCES.items():
        require(previous.pop(name, None) == expected, "/observation_timing/"+name, "missing or changed observation_timing source")
    for name, (old, current) in OBSERVATION_TIMING_EDITS.items():
        require(previous.get(name) == current, "/observation_timing/"+name, "unreviewed observation_timing change")
        previous[name] = old
    return previous


def bellman_inventory(files):
    previous = benders_inventory(files)
    for name, expected in BENDERS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/benders/"+name, "missing or changed benders source")
    for name, (old, current) in BENDERS_EDITS.items():
        require(previous.get(name) == current, "/benders/"+name, "unreviewed benders change")
        previous[name] = old
    return previous


def history_policies_inventory(files):
    previous = bellman_inventory(files)
    for name, expected in BELLMAN_SOURCES.items():
        require(previous.pop(name, None) == expected, "/bellman/"+name, "missing or changed bellman source")
    for name, (old, current) in BELLMAN_EDITS.items():
        require(previous.get(name) == current, "/bellman/"+name, "unreviewed bellman change")
        previous[name] = old
    return previous


def real_bounds_inventory(files):
    previous = history_policies_inventory(files)
    for name, expected in HISTORY_POLICIES_SOURCES.items():
        require(previous.pop(name, None) == expected, "/history_policies/"+name, "missing or changed history_policies source")
    for name, (old, current) in HISTORY_POLICIES_EDITS.items():
        require(previous.get(name) == current, "/history_policies/"+name, "unreviewed history_policies change")
        previous[name] = old
    return previous


def descent_inventory(files):
    previous = real_bounds_inventory(files)
    for name, expected in REAL_BOUNDS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/real_bounds/"+name, "missing or changed real_bounds source")
    for name, (old, current) in REAL_BOUNDS_EDITS.items():
        require(previous.get(name) == current, "/real_bounds/"+name, "unreviewed real_bounds change")
        previous[name] = old
    return previous


def queue_work_inventory(files):
    previous = descent_inventory(files)
    for name, expected in DESCENT_SOURCES.items():
        require(previous.pop(name, None) == expected, "/descent/"+name, "missing or changed descent source")
    for name, (old, current) in DESCENT_EDITS.items():
        require(previous.get(name) == current, "/descent/"+name, "unreviewed descent change")
        previous[name] = old
    return previous


def retention_backup_inventory(files):
    previous = queue_work_inventory(files)
    for name, expected in QUEUE_WORK_SOURCES.items():
        require(previous.pop(name, None) == expected, "/queue_work/"+name, "missing or changed queue_work source")
    for name, (old, current) in QUEUE_WORK_EDITS.items():
        require(previous.get(name) == current, "/queue_work/"+name, "unreviewed queue_work change")
        previous[name] = old
    return previous


def retention_delivery_inventory(files):
    previous = retention_backup_inventory(files)
    for name, expected in RETENTION_BACKUP_SOURCES.items():
        require(previous.pop(name, None) == expected, "/retention_backup/"+name, "missing or changed retention_backup source")
    for name, (old, current) in RETENTION_BACKUP_EDITS.items():
        require(previous.get(name) == current, "/retention_backup/"+name, "unreviewed retention_backup change")
        previous[name] = old
    return previous


def retention_review_inventory(files):
    previous = retention_delivery_inventory(files)
    for name, expected in RETENTION_DELIVERY_SOURCES.items():
        require(previous.pop(name, None) == expected, "/retention_delivery/"+name, "missing or changed retention_delivery source")
    for name, (old, current) in RETENTION_DELIVERY_EDITS.items():
        require(previous.get(name) == current, "/retention_delivery/"+name, "unreviewed retention_delivery change")
        previous[name] = old
    return previous


def grant_lock_inventory(files):
    previous = retention_review_inventory(files)
    for name, expected in RETENTION_REVIEW_SOURCES.items():
        require(previous.pop(name, None) == expected, "/retention_review/"+name, "missing or changed retention_review source")
    for name, (old, current) in RETENTION_REVIEW_EDITS.items():
        require(previous.get(name) == current, "/retention_review/"+name, "unreviewed retention_review change")
        previous[name] = old
    return previous


def expiry_inventory(files):
    previous = grant_lock_inventory(files)
    for name, expected in GRANT_LOCK_SOURCES.items():
        require(previous.pop(name, None) == expected, "/grant_lock/"+name, "missing or changed grant_lock source")
    for name, (old, current) in GRANT_LOCK_EDITS.items():
        require(previous.get(name) == current, "/grant_lock/"+name, "unreviewed grant_lock change")
        previous[name] = old
    return previous


def close_nine_inventory(files):
    previous = expiry_inventory(files)
    for name, expected in EXPIRY_SOURCES.items():
        require(previous.pop(name, None) == expected, "/expiry/"+name, "missing or changed expiry source")
    for name, (old, current) in EXPIRY_EDITS.items():
        require(previous.get(name) == current, "/expiry/"+name, "unreviewed expiry change")
        previous[name] = old
    return previous


def retention_inventory(files):
    previous = close_nine_inventory(files)
    for name, expected in CLOSE_NINE_SOURCES.items():
        require(previous.pop(name, None) == expected, "/close_nine/"+name, "missing or changed close_nine source")
    for name, (old, current) in CLOSE_NINE_EDITS.items():
        require(previous.get(name) == current, "/close_nine/"+name, "unreviewed close_nine change")
        previous[name] = old
    return previous


def close_eight_inventory(files):
    previous = retention_inventory(files)
    for name, expected in RETENTION_SOURCES.items():
        require(previous.pop(name, None) == expected, "/retention/"+name, "missing or changed retention source")
    for name, (old, current) in RETENTION_EDITS.items():
        require(previous.get(name) == current, "/retention/"+name, "unreviewed retention change")
        previous[name] = old
    return previous


def close_seven_inventory(files):
    previous = close_eight_inventory(files)
    for name, expected in CLOSE_EIGHT_SOURCES.items():
        require(previous.pop(name, None) == expected, "/close_eight/"+name, "missing or changed close_eight source")
    for name, (old, current) in CLOSE_EIGHT_EDITS.items():
        require(previous.get(name) == current, "/close_eight/"+name, "unreviewed close_eight change")
        previous[name] = old
    return previous


def close_six_inventory(files):
    previous = close_seven_inventory(files)
    for name, expected in CLOSE_SEVEN_SOURCES.items():
        require(previous.pop(name, None) == expected, "/close_seven/"+name, "missing or changed close_seven source")
    return previous


def close_five_inventory(files):
    previous = close_six_inventory(files)
    for name, expected in CLOSE_SIX_SOURCES.items():
        require(previous.pop(name, None) == expected, "/close_six/"+name, "missing or changed close_six source")
    return previous


def close_four_inventory(files):
    previous = close_five_inventory(files)
    for name, expected in CLOSE_FIVE_SOURCES.items():
        require(previous.pop(name, None) == expected, "/close_five/"+name, "missing or changed close_five source")
    return previous


def close_three_inventory(files):
    previous = close_four_inventory(files)
    for name, expected in CLOSE_FOUR_SOURCES.items():
        require(previous.pop(name, None) == expected, "/close_four/"+name, "missing or changed close_four source")
    return previous


def close_two_inventory(files):
    previous = close_three_inventory(files)
    for name, expected in CLOSE_THREE_SOURCES.items():
        require(previous.pop(name, None) == expected, "/close_three/"+name, "missing or changed close_three source")
    return previous


def close_one_inventory(files):
    previous = close_two_inventory(files)
    for name, expected in CLOSE_TWO_SOURCES.items():
        require(previous.pop(name, None) == expected, "/close_two/"+name, "missing or changed close_two source")
    return previous


def cost_prefix_inventory(files):
    previous = close_one_inventory(files)
    for name, expected in CLOSE_ONE_SOURCES.items():
        require(previous.pop(name, None) == expected, "/close_one/"+name, "missing or changed close_one source")
    return previous


def measurement_rates_inventory(files):
    previous = cost_prefix_inventory(files)
    for name, expected in COST_PREFIX_SOURCES.items():
        require(previous.pop(name, None) == expected, "/cost_prefix/"+name, "missing or changed cost_prefix source")
    for name, (old, current) in COST_PREFIX_EDITS.items():
        require(previous.get(name) == current, "/cost_prefix/"+name, "unreviewed cost_prefix change")
        previous[name] = old
    return previous


def training_contacts_inventory(files):
    previous = measurement_rates_inventory(files)
    for name, expected in MEASUREMENT_RATES_SOURCES.items():
        require(previous.pop(name, None) == expected, "/measurement_rates/"+name, "missing or changed measurement_rates source")
    for name, (old, current) in MEASUREMENT_RATES_EDITS.items():
        require(previous.get(name) == current, "/measurement_rates/"+name, "unreviewed measurement_rates change")
        previous[name] = old
    return previous


def empty_keys_inventory(files):
    previous = training_contacts_inventory(files)
    for name, (old, current) in TRAINING_CONTACTS_EDITS.items():
        require(previous.get(name) == current, "/training_contacts/"+name, "unreviewed training_contacts change")
        previous[name] = old
    return previous


def keyed_optimum_inventory(files):
    previous = empty_keys_inventory(files)
    for name, (old, current) in EMPTY_KEYS_EDITS.items():
        require(previous.get(name) == current, "/empty_keys/"+name, "unreviewed empty_keys change")
        previous[name] = old
    return previous


def prior_status_inventory(files):
    previous = keyed_optimum_inventory(files)
    for name, expected in KEYED_OPTIMUM_SOURCES.items():
        require(previous.pop(name, None) == expected, "/keyed_optimum/"+name, "missing or changed keyed_optimum source")
    for name, (old, current) in KEYED_OPTIMUM_EDITS.items():
        require(previous.get(name) == current, "/keyed_optimum/"+name, "unreviewed keyed_optimum change")
        previous[name] = old
    return previous


def keyed_types_inventory(files):
    previous = prior_status_inventory(files)
    for name, (old, current) in PRIOR_STATUS_EDITS.items():
        require(previous.get(name) == current, "/prior_status/"+name, "unreviewed prior_status change")
        previous[name] = old
    return previous


def paired_time_inventory(files):
    previous = keyed_types_inventory(files)
    for name, expected in KEYED_TYPES_SOURCES.items():
        require(previous.pop(name, None) == expected, "/keyed_types/"+name, "missing or changed keyed_types source")
    for name, (old, current) in KEYED_TYPES_EDITS.items():
        require(previous.get(name) == current, "/keyed_types/"+name, "unreviewed keyed_types change")
        previous[name] = old
    return previous


def revision_source_inventory(files):
    previous = paired_time_inventory(files)
    for name, expected in PAIRED_TIME_SOURCES.items():
        require(previous.pop(name, None) == expected, "/paired_time/"+name, "missing or changed paired_time source")
    for name, (old, current) in PAIRED_TIME_EDITS.items():
        require(previous.get(name) == current, "/paired_time/"+name, "unreviewed paired_time change")
        previous[name] = old
    return previous


def keyed_rational_inventory(files):
    previous = revision_source_inventory(files)
    for name, expected in REVISION_SOURCE_SOURCES.items():
        require(previous.pop(name, None) == expected, "/revision_source/"+name, "missing or changed revision_source source")
    for name, (old, current) in REVISION_SOURCE_EDITS.items():
        require(previous.get(name) == current, "/revision_source/"+name, "unreviewed revision_source change")
        previous[name] = old
    return previous


def keyed_domain_inventory(files):
    previous = keyed_rational_inventory(files)
    for name, expected in KEYED_RATIONAL_SOURCES.items():
        require(previous.pop(name, None) == expected, "/keyed_rational/"+name, "missing or changed keyed_rational source")
    for name, (old, current) in KEYED_RATIONAL_EDITS.items():
        require(previous.get(name) == current, "/keyed_rational/"+name, "unreviewed keyed_rational change")
        previous[name] = old
    return previous


def scale_registration_inventory(files):
    previous = keyed_domain_inventory(files)
    for name, expected in KEYED_DOMAIN_SOURCES.items():
        require(previous.pop(name, None) == expected, "/keyed_domain/"+name, "missing or changed keyed_domain source")
    for name, (old, current) in KEYED_DOMAIN_EDITS.items():
        require(previous.get(name) == current, "/keyed_domain/"+name, "unreviewed keyed_domain change")
        previous[name] = old
    return previous


def vector_claims_inventory(files):
    previous = scale_registration_inventory(files)
    for name, expected in SCALE_REGISTRATION_SOURCES.items():
        require(previous.pop(name, None) == expected, "/scale_registration/"+name, "missing or changed scale_registration source")
    for name, (old, current) in SCALE_REGISTRATION_EDITS.items():
        require(previous.get(name) == current, "/scale_registration/"+name, "unreviewed scale_registration change")
        previous[name] = old
    return previous


def translation_fields_inventory(files):
    previous = vector_claims_inventory(files)
    for name, expected in VECTOR_CLAIMS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/vector_claims/"+name, "missing or changed vector_claims source")
    for name, (old, current) in VECTOR_CLAIMS_EDITS.items():
        require(previous.get(name) == current, "/vector_claims/"+name, "unreviewed vector_claims change")
        previous[name] = old
    return previous


def replay_diff_inventory(files):
    previous = translation_fields_inventory(files)
    for name, expected in TRANSLATION_FIELDS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/translation_fields/"+name, "missing or changed translation_fields source")
    for name, (old, current) in TRANSLATION_FIELDS_EDITS.items():
        require(previous.get(name) == current, "/translation_fields/"+name, "unreviewed translation_fields change")
        previous[name] = old
    return previous


def key_visits_inventory(files):
    previous = replay_diff_inventory(files)
    for name, expected in REPLAY_DIFF_SOURCES.items():
        require(previous.pop(name, None) == expected, "/replay_diff/"+name, "missing or changed replay_diff source")
    for name, (old, current) in REPLAY_DIFF_EDITS.items():
        require(previous.get(name) == current, "/replay_diff/"+name, "unreviewed replay_diff change")
        previous[name] = old
    return previous


def contacts_inventory(files):
    previous = key_visits_inventory(files)
    for name, expected in KEY_VISITS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/key_visits/"+name, "missing or changed key_visits source")
    for name, (old, current) in KEY_VISITS_EDITS.items():
        require(previous.get(name) == current, "/key_visits/"+name, "unreviewed key_visits change")
        previous[name] = old
    return previous


def delivery_json_inventory(files):
    previous = contacts_inventory(files)
    for name, expected in CONTACTS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/contacts/"+name, "missing or changed contacts source")
    for name, (old, current) in CONTACTS_EDITS.items():
        require(previous.get(name) == current, "/contacts/"+name, "unreviewed contacts change")
        previous[name] = old
    return previous


def delivery_archive_inventory(files):
    previous = delivery_json_inventory(files)
    for name, (old, current) in DELIVERY_JSON_EDITS.items():
        require(previous.get(name) == current, "/delivery_json/"+name, "unreviewed delivery_json change")
        previous[name] = old
    return previous


def output_claims_inventory(files):
    previous = delivery_archive_inventory(files)
    for name, expected in DELIVERY_ARCHIVE_SOURCES.items():
        require(previous.pop(name, None) == expected, "/delivery_archive/"+name, "missing or changed delivery_archive source")
    for name, (old, current) in DELIVERY_ARCHIVE_EDITS.items():
        require(previous.get(name) == current, "/delivery_archive/"+name, "unreviewed delivery_archive change")
        previous[name] = old
    return previous


def expected_inventory(files):
    previous = output_claims_inventory(files)
    for name, expected in OUTPUT_CLAIMS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/output_claims/"+name, "missing or changed output_claims source")
    for name, (old, current) in OUTPUT_CLAIMS_EDITS.items():
        require(previous.get(name) == current, "/output_claims/"+name, "unreviewed output_claims change")
        previous[name] = old
    return previous


def cost_scans_inventory(files):
    previous = expected_inventory(files)
    for name, expected in EXPECTED_SOURCES.items():
        require(previous.pop(name, None) == expected, "/expected/"+name, "missing or changed expected source")
    for name, (old, current) in EXPECTED_EDITS.items():
        require(previous.get(name) == current, "/expected/"+name, "unreviewed expected change")
        previous[name] = old
    return previous


def exchange_limits_inventory(files):
    previous = cost_scans_inventory(files)
    for name, expected in COST_SCANS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/cost_scans/"+name, "missing or changed cost_scans source")
    for name, (old, current) in COST_SCANS_EDITS.items():
        require(previous.get(name) == current, "/cost_scans/"+name, "unreviewed cost_scans change")
        previous[name] = old
    return previous


def metered_inventory(files):
    previous = exchange_limits_inventory(files)
    for name, expected in EXCHANGE_LIMITS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/exchange_limits/"+name, "missing or changed exchange_limits source")
    for name, (old, current) in EXCHANGE_LIMITS_EDITS.items():
        require(previous.get(name) == current, "/exchange_limits/"+name, "unreviewed exchange_limits change")
        previous[name] = old
    return previous


def keyed_inventory(files):
    previous = metered_inventory(files)
    for name, expected in METERED_SOURCES.items():
        require(previous.pop(name, None) == expected, "/metered/"+name, "missing or changed metered source")
    for name, (old, current) in METERED_EDITS.items():
        require(previous.get(name) == current, "/metered/"+name, "unreviewed metered change")
        previous[name] = old
    return previous


def delivery_link_inventory(files):
    previous = keyed_inventory(files)
    for name, expected in KEYED_SOURCES.items():
        require(previous.pop(name, None) == expected, "/keyed/"+name, "missing or changed keyed source")
    for name, (old, current) in KEYED_EDITS.items():
        require(previous.get(name) == current, "/keyed/"+name, "unreviewed keyed change")
        previous[name] = old
    return previous


def fixed_events_inventory(files):
    previous = delivery_link_inventory(files)
    for name, expected in DELIVERY_LINK_SOURCES.items():
        require(previous.pop(name, None) == expected, "/delivery_link/"+name, "missing or changed delivery_link source")
    for name, (old, current) in DELIVERY_LINK_EDITS.items():
        require(previous.get(name) == current, "/delivery_link/"+name, "unreviewed delivery_link change")
        previous[name] = old
    return previous


def transition_inventory(files):
    previous = fixed_events_inventory(files)
    for name, expected in FIXED_EVENTS_SOURCES.items():
        require(previous.pop(name, None) == expected, "/fixed_events/"+name, "missing or changed fixed_events source")
    return previous


def conflict_inventory(files):
    previous = transition_inventory(files)
    for name, expected in TRANSITION_SOURCES.items():
        require(previous.pop(name, None) == expected, "/transition/"+name, "missing or changed transition source")
    for name, (old, current) in TRANSITION_EDITS.items():
        require(previous.get(name) == current, "/transition/"+name, "unreviewed transition change")
        previous[name] = old
    return previous


def jsp_platform_inventory(files):
    previous = conflict_inventory(files)
    for name, expected in CONFLICT_SOURCES.items():
        require(previous.pop(name, None) == expected, "/conflict/"+name, "missing or changed conflict source")
    for name, (old, current) in CONFLICT_EDITS.items():
        require(previous.get(name) == current, "/conflict/"+name, "unreviewed conflict change")
        previous[name] = old
    return previous


def box_exchange_inventory(files):
    previous = jsp_platform_inventory(files)
    for name, expected in JSP_PLATFORM_SOURCES.items():
        require(previous.pop(name, None) == expected, "/jsp_platform/"+name, "missing or changed jsp_platform source")
    return previous


def revision_archive_inventory(files):
    previous = box_exchange_inventory(files)
    for name, expected in BOX_EXCHANGE_SOURCES.items():
        require(previous.pop(name, None) == expected, "/box_exchange/"+name, "missing or changed box_exchange source")
    for name, (old, current) in BOX_EXCHANGE_EDITS.items():
        require(previous.get(name) == current, "/box_exchange/"+name, "unreviewed box_exchange change")
        previous[name] = old
    return previous


def gate_repair_inventory(files):
    previous = revision_archive_inventory(files)
    for name, expected in REVISION_ARCHIVE_SOURCES.items():
        require(previous.pop(name, None) == expected, "/revision_archive/"+name, "missing or changed revision_archive source")
    for name, (old, current) in REVISION_ARCHIVE_EDITS.items():
        require(previous.get(name) == current, "/revision_archive/"+name, "unreviewed revision_archive change")
        previous[name] = old
    return previous


def live_grant_inventory(files):
    previous = gate_repair_inventory(files)
    for name, (old, current) in GATE_REPAIR_EDITS.items():
        require(previous.get(name) == current, "/gate_repair/"+name, "unreviewed gate_repair change")
        previous[name] = old
    return previous


def mathlib_test_inventory(files):
    previous = live_grant_inventory(files)
    for name, expected in LIVE_GRANT_SOURCES.items():
        require(previous.pop(name, None) == expected, "/live_grant/"+name, "missing or changed live_grant source")
    for name, (old, current) in LIVE_GRANT_EDITS.items():
        require(previous.get(name) == current, "/live_grant/"+name, "unreviewed live_grant change")
        previous[name] = old
    return previous


def named_inventory(files):
    previous = mathlib_test_inventory(files)
    for name, (old, current) in MATHLIB_TEST_EDITS.items():
        require(previous.get(name) == current, "/mathlib_test/"+name, "unreviewed mathlib_test change")
        previous[name] = old
    return previous


def extension_inventory(files):
    previous = named_inventory(files)
    for name, expected in NAMED_SOURCES.items():
        require(previous.pop(name, None) == expected, "/named/"+name, "missing or changed named source")
    for name, (old, current) in NAMED_EDITS.items():
        require(previous.get(name) == current, "/named/"+name, "unreviewed named change")
        previous[name] = old
    return previous


def repair_inventory(files):
    previous = extension_inventory(files)
    for name, expected in EXTENSION_SOURCES.items():
        require(previous.pop(name, None) == expected, "/extension/"+name, "missing or changed extension source")
    return previous


def intent_inventory(files):
    previous = repair_inventory(files)
    for name, expected in REPAIR_SOURCES.items():
        require(previous.pop(name, None) == expected, "/repair/"+name, "missing or changed repair source")
    return previous


def source_order_inventory(files):
    previous = intent_inventory(files)
    for name, expected in INTENT_SOURCES.items():
        require(previous.pop(name, None) == expected, "/intent/"+name, "missing or changed intent source")
    return previous


def dynamic_inventory(files):
    previous = source_order_inventory(files)
    for name, expected in SOURCE_ORDER_SOURCES.items():
        require(previous.pop(name, None) == expected, "/source_order/"+name, "missing or changed source_order source")
    for name, (old, current) in SOURCE_ORDER_EDITS.items():
        require(previous.get(name) == current, "/source_order/"+name, "unreviewed source_order change")
        previous[name] = old
    return previous


def paired_inventory(files):
    previous = dynamic_inventory(files)
    for name, expected in DYNAMIC_SOURCES.items():
        require(previous.pop(name, None) == expected, "/dynamic/"+name, "missing or changed dynamic source")
    for name, (old, current) in DYNAMIC_EDITS.items():
        require(previous.get(name) == current, "/dynamic/"+name, "unreviewed dynamic change")
        previous[name] = old
    return previous


def withdrawal_inventory(files):
    previous = paired_inventory(files)
    for name, expected in PAIRED_SOURCES.items():
        require(previous.pop(name, None) == expected, "/paired/"+name, "missing or changed paired evaluation")
    return previous


def unit_order_inventory(files):
    previous = withdrawal_inventory(files)
    for name, expected in WITHDRAWAL_SOURCES.items():
        require(previous.pop(name, None) == expected, "/withdrawal/"+name, "missing or changed withdrawal test")
    for name, (old, current) in WITHDRAWAL_EDITS.items():
        require(previous.get(name) == current, "/withdrawal/"+name, "unreviewed theorem binding change")
        previous[name] = old
    return previous


def cost_review_inventory(files):
    previous = unit_order_inventory(files)
    for name, (old, current) in UNIT_ORDER_EDITS.items():
        require(previous.get(name) == current, "/unit-order/"+name, "unreviewed unit serialization change")
        previous[name] = old
    return previous


def platform_inventory(files):
    previous = cost_review_inventory(files)
    for name, expected in COST_REVIEW_SOURCES.items():
        require(previous.pop(name, None) == expected, "/cost-review/"+name, "missing or changed cost recheck")
    return previous


def measurement_inventory(files):
    previous = platform_inventory(files)
    for name, expected in PLATFORM_SOURCES.items():
        require(previous.pop(name, None) == expected, "/branch-platform/"+name, "missing or changed branch recheck")
    return previous


def finite_inventory(files):
    previous = measurement_inventory(files)
    for name, expected in MEASUREMENT_SOURCES.items():
        require(previous.pop(name, None) == expected, "/measurements/"+name, "missing or changed observation source")
    return previous


def reach_inventory(files):
    previous = finite_inventory(files)
    for name, expected in FINITE_SOURCES.items():
        require(previous.pop(name, None) == expected, "/finite/"+name, "missing or changed finite expansion")
    return previous


def single_open_inventory(files):
    previous = reach_inventory(files)
    for name, expected in REACH_SOURCES.items():
        require(previous.pop(name, None) == expected, "/reachability/"+name, "missing or changed domain checker")
    for name, (old, current) in REACH_EDITS.items():
        require(previous.get(name) == current, "/reachability/"+name, "unreviewed order checker change")
        previous[name] = old
    return previous


def cost_inventory(files):
    previous = single_open_inventory(files)
    for name, expected in SINGLE_OPEN_SOURCES.items():
        require(previous.pop(name, None) == expected, "/single-open/"+name, "missing or changed evaluation test")
    for name, (old, current) in SINGLE_OPEN_EDITS.items():
        require(previous.get(name) == current, "/single-open/"+name, "unreviewed selection host change")
        previous[name] = old
    return previous


def order_inventory(files):
    previous = cost_inventory(files)
    for name, expected in COST_SOURCES.items():
        require(previous.pop(name, None) == expected, "/task-cost/"+name, "missing or changed cost source")
    return previous


def vector_domain_inventory(files):
    previous = order_inventory(files)
    for name, expected in ORDER_SOURCES.items():
        require(previous.pop(name, None) == expected, "/vector-order/"+name, "missing or changed order source")
    return previous


def domain_inventory(files):
    previous = vector_domain_inventory(files)
    for name, (old, current) in VECTOR_DOMAIN_EDITS.items():
        require(previous.get(name) == current, "/vector-domain/"+name, "unreviewed domain proof change")
        previous[name] = old
    return previous


def handoff_inventory(files):
    previous = domain_inventory(files)
    for name, expected in DOMAIN_SOURCES.items():
        require(previous.pop(name, None) == expected, "/domain/"+name, "missing or changed domain source")
    for name, (old, current) in DOMAIN_EDITS.items():
        require(previous.get(name) == current, "/domain/"+name, "unreviewed task domain change")
        previous[name] = old
    return previous


def branch_client_inventory(files):
    previous = handoff_inventory(files)
    for name, expected in HANDOFF_SOURCES.items():
        require(previous.pop(name, None) == expected, "/handoff/"+name, "missing or changed handoff source")
    return previous


def task_diagnostic_inventory(files):
    files = branch_client_inventory(files)
    previous = dict(files)
    for name, (old, new) in BRANCH_CLIENT_EDITS.items():
        require(previous.get(name) == new, "/branch-client/"+name, "unreviewed branch client change")
        previous[name] = old
    return previous


def agent_host_inventory(files):
    files = task_diagnostic_inventory(files)
    previous = dict(files)
    for name, (old, new) in TASK_DIAGNOSTIC_EDITS.items():
        require(previous.get(name) == new, "/task-diagnostics/"+name, "unreviewed task diagnostic change")
        previous[name] = old
    return previous


def privacy_inventory(files):
    files = agent_host_inventory(files)
    previous = dict(files)
    for name, (old, new) in HOST_DIAGNOSTIC_EDITS.items():
        require(previous.get(name) == new, "/agent-host/"+name, "missing or changed host diagnostic policy")
        previous[name] = old
    return previous


def discovery_inventory(files):
    files = privacy_inventory(files)
    previous = dict(files)
    for name, (old, new) in PRIVACY_EDITS.items():
        require(previous.get(name) == new, "/agent-privacy/"+name, "missing or changed rejection policy")
        previous[name] = old
    return previous


def reglog_inventory(files):
    files = discovery_inventory(files)
    previous = dict(files)
    for name, digest in DISCOVERY_SOURCES.items():
        require(previous.pop(name, None) == digest, "/discovery/"+name, "missing or changed discovery source")
    for name, (old, new) in DISCOVERY_EDITS.items():
        require(previous.get(name) == new, "/discovery/"+name, "missing or changed discovery binding")
        previous[name] = old
    return previous


def recourse_inventory(files):
    files = reglog_inventory(files)
    previous = dict(files)
    for name, digest in REGRESSION_AUDIT_SOURCES.items():
        require(previous.pop(name, None) == digest, "/regression-audit/"+name, "missing or changed regression audit source")
    for name, (old, new) in REGRESSION_AUDIT_EDITS.items():
        require(previous.get(name) == new, "/regression-audit/"+name, "missing or changed regression audit binding")
        previous[name] = old
    return previous


def information_inventory(files):
    files = recourse_inventory(files)
    previous = dict(files)
    for name, digest in RECOURSE_SOURCES.items():
        require(previous.pop(name, None) == digest, "/recourse/"+name, "missing or changed recourse source")
    for name, (old, new) in RECOURSE_EDITS.items():
        require(previous.get(name) == new, "/recourse/"+name, "missing or changed recourse binding")
        previous[name] = old
    return previous


def gate_inventory(files):
    files = information_inventory(files)
    previous = dict(files)
    for name, digest in INFORMATION_SOURCES.items():
        require(previous.pop(name, None) == digest, "/information/"+name, "missing or changed information source")
    for name, (old, new) in INFORMATION_EDITS.items():
        require(previous.get(name) == new, "/information/"+name, "missing or changed information binding")
        previous[name] = old
    return previous


def path_audit_inventory(files):
    files = gate_inventory(files)
    previous = dict(files)
    for name, digest in GATE_SOURCES.items():
        require(previous.pop(name, None) == digest, "/gate/"+name, "missing or changed module audit source")
    for name, (old, new) in GATE_EDITS.items():
        require(previous.get(name) == new, "/gate/"+name, "missing or changed module audit binding")
        previous[name] = old
    return previous


def revocation_inventory(files):
    files = path_audit_inventory(files)
    previous = dict(files)
    for name, (old, new) in PATH_AUDIT_EDITS.items():
        require(previous.get(name) == new, "/path_audit/"+name, "missing or changed path audit binding")
        previous[name] = old
    return previous


def audit_inventory(files):
    files = revocation_inventory(files)
    previous = dict(files)
    for name, digest in REVOCATION_SOURCES.items():
        require(previous.pop(name, None) == digest, "/revocation/"+name, "missing or changed revocation source")
    for name, (old, new) in REVOCATION_EDITS.items():
        require(previous.get(name) == new, "/revocation/"+name, "missing or changed revocation binding")
        previous[name] = old
    return previous


def wire_inventory(files):
    files = audit_inventory(files)
    previous = dict(files)
    for name, digest in AUDIT_SOURCES.items():
        require(previous.pop(name, None) == digest, "/audit/"+name, "missing or changed audit source")
    for name, (old, new) in AUDIT_EDITS.items():
        require(previous.get(name) == new, "/audit/"+name, "missing or changed audit binding")
        previous[name] = old
    return previous


def policy_inventory(files):
    files = wire_inventory(files)
    previous = dict(files)
    for name, digest in WIRE_SOURCES.items():
        require(previous.pop(name, None) == digest, "/wire/"+name, "missing or changed input limit source")
    for name, (old, new) in WIRE_EDITS.items():
        require(previous.get(name) == new, "/wire/"+name, "missing or changed input limit binding")
        previous[name] = old
    return previous


def enclosure_inventory(files):
    files = policy_inventory(files)
    previous = dict(files)
    for name, digest in POLICY_SOURCES.items():
        require(previous.pop(name, None) == digest, "/policy/"+name, "missing or changed policy source")
    for name, (old, new) in POLICY_EDITS.items():
        require(previous.get(name) == new, "/policy/"+name, "missing or changed policy binding")
        previous[name] = old
    return previous


def sound_inventory(files):
    files = enclosure_inventory(files)
    previous = dict(files)
    for name, digest in ENCLOSURE_SOURCES.items():
        require(previous.pop(name, None) == digest, "/enclosure/"+name, "missing or changed enclosure source")
    for name, (old, new) in ENCLOSURE_EDITS.items():
        require(previous.get(name) == new, "/enclosure/"+name, "missing or changed enclosure binding")
        previous[name] = old
    return previous


def queue_inventory(files):
    files = sound_inventory(files)
    previous = dict(files)
    for name, digest in SOUND_SOURCES.items():
        require(previous.pop(name, None) == digest, "/queue-sound/"+name, "missing or changed queue soundness source")
    for name, (old, new) in SOUND_EDITS.items():
        require(previous.get(name) == new, "/queue-sound/"+name, "missing or changed queue soundness binding")
        previous[name] = old
    return previous


def frontier_inventory(files):
    files = queue_inventory(files)
    previous = dict(files)
    for name, digest in QUEUE_SOURCES.items():
        require(previous.pop(name, None) == digest, "/queue/"+name, "missing or changed queue source")
    for name, (old, new) in QUEUE_EDITS.items():
        require(previous.get(name) == new, "/queue/"+name, "missing or changed queue binding")
        previous[name] = old
    return previous


def change_inventory(files):
    files = frontier_inventory(files)
    previous = dict(files)
    for name, digest in FRONTIER_SOURCES.items():
        require(previous.pop(name, None) == digest, "/frontier/"+name, "missing or changed frontier source")
    for name, (old, new) in FRONTIER_EDITS.items():
        require(previous.get(name) == new, "/frontier/"+name, "missing or changed frontier binding")
        previous[name] = old
    return previous


def monitor_inventory(files):
    files = change_inventory(files)
    previous = dict(files)
    for name, digest in CHANGE_SOURCES.items():
        require(previous.pop(name, None) == digest, "/changes/"+name, "missing or changed comparison source")
    for name, (old, new) in CHANGE_EDITS.items():
        require(previous.get(name) == new, "/changes/"+name, "missing or changed revision binding")
        previous[name] = old
    return previous


def cut_inventory(files):
    files = monitor_inventory(files)
    previous = dict(files)
    for name, digest in MONITOR_SOURCES.items():
        require(previous.pop(name, None) == digest, "/monitor/"+name, "missing or changed monitored execution source")
    for name, (old, new) in MONITOR_EDITS.items():
        require(previous.get(name) == new, "/monitor/"+name, "missing or changed execution proof binding")
        previous[name] = old
    return previous


def surface_inventory(files):
    files = cut_inventory(files)
    previous = dict(files)
    for name, digest in CUT_SOURCES.items():
        require(previous.pop(name, None) == digest, "/cut/"+name, "missing or changed loop proof")
    for name, (old, new) in CUT_EDITS.items():
        require(previous.get(name) == new, "/cut/"+name, "missing or changed invariant binding")
        previous[name] = old
    return previous


def structured_inventory(files):
    files = surface_inventory(files)
    previous = dict(files)
    for name, digest in SURFACE_SOURCES.items():
        require(previous.pop(name, None) == digest, "/source/"+name, "missing or changed source semantics")
    for name, (old, new) in SURFACE_EDITS.items():
        require(previous.get(name) == new, "/source/"+name, "missing or changed source binding")
        previous[name] = old
    return previous


def table_inventory(files):
    files = structured_inventory(files)
    previous = dict(files)
    for name, digest in STRUCTURED_SOURCES.items():
        require(previous.pop(name, None) == digest, "/source/"+name, "missing or changed structured semantics")
    for name, (old, new) in STRUCTURED_EDITS.items():
        require(previous.get(name) == new, "/source/"+name, "missing or changed program verification")
        previous[name] = old
    return previous


def m1_review_inventory(files):
    files = table_inventory(files)
    previous = dict(files)
    for name, digest in TABLE_SOURCES.items():
        require(previous.pop(name, None) == digest, "/source/"+name, "missing or changed table semantics")
    for name, (old, new) in TABLE_EDITS.items():
        require(previous.get(name) == new, "/source/"+name, "missing or changed write verification")
        previous[name] = old
    return previous


def frames_inventory(files):
    files = m1_review_inventory(files)
    previous = dict(files)
    for name, (old, new) in REVIEW_EDITS.items():
        require(previous.get(name) == new, "/source/"+name, "missing or changed regression review")
        previous[name] = old
    return previous


def stop_inventory(files):
    files = frames_inventory(files)
    for name, digest in FRAME_SOURCES.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed table example or loop tests")
    previous = {name: digest for name, digest in files.items() if name not in FRAME_SOURCES}
    for name, (old, new) in FRAME_EDITS.items():
        require(previous.get(name) == new, "/source/"+name, "missing or changed loop or backtracking proof")
        previous[name] = old
    return previous


def regression_inventory(files):
    files = stop_inventory(files)
    for name, digest in STOP_SOURCES.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed host stop record implementation")
    previous = {name: digest for name, digest in files.items() if name not in STOP_SOURCES}
    for name, (old, new) in STOP_EDITS.items():
        require(previous.get(name) == new, "/source/"+name, "missing or changed guard integration")
        previous[name] = old
    return previous


def dimensions_inventory(files):
    files = regression_inventory(files)
    for name, digest in REGRESSION_SOURCES.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed F0 archive")
    previous = {name: digest for name, digest in files.items() if name not in REGRESSION_SOURCES}
    for name, (old, new) in REGRESSION_EDITS.items():
        require(previous.get(name) == new, "/source/"+name, "missing or changed regression source")
        previous[name] = old
    return previous


def guard_inventory(files):
    files = dimensions_inventory(files)
    for name, digest in DIMENSIONS_SOURCES.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed dimensional or M1 review source")
    previous = {name: digest for name, digest in files.items() if name not in DIMENSIONS_SOURCES}
    for name, (old, new) in DIMENSIONS_EDITS.items():
        require(previous.get(name) == new, "/source/"+name, "missing or changed dimensional or M1 review integration")
        previous[name] = old
    return previous


def local_inventory(files):
    files = guard_inventory(files)
    for name, digest in GUARD_SOURCES.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed guarded verification source")
    previous = {name: digest for name, digest in files.items() if name not in GUARD_SOURCES}
    for name, (old, new) in GUARD_EDITS.items():
        require(previous.get(name) == new, "/source/"+name, "missing or changed guarded verification integration")
        previous[name] = old
    return previous


def input_inventory(files):
    files = local_inventory(files)
    for name, digest in LOCAL_SOURCES.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed local obligation source")
    previous = {name: digest for name, digest in files.items() if name not in LOCAL_SOURCES}
    for name, (old, new) in LOCAL_EDITS.items():
        require(previous.get(name) == new, "/source/"+name, "missing or changed local obligation integration")
        previous[name] = old
    return previous


def scope_inventory(files):
    files = input_inventory(files)
    for name, digest in INPUT_SOURCES.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed input semantics source")
    previous = {name: digest for name, digest in files.items() if name not in INPUT_SOURCES}
    for name, (old, new) in INPUT_EDITS.items():
        require(previous.get(name) == new, "/source/"+name, "missing or changed input semantics integration")
        previous[name] = old
    return previous


def task_inventory(files):
    files = scope_inventory(files)
    for name, digest in SCOPE_SOURCES.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed scope source")
    previous = {name: digest for name, digest in files.items() if name not in SCOPE_SOURCES}
    for name, (old, new) in SCOPE_EDITS.items():
        require(previous.get(name) == new, "/source/"+name, "missing or changed adapter integration")
        previous[name] = old
    return previous


def strict_inventory(files):
    files = task_inventory(files)
    for name, digest in TASK_REVISIONS.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed task revision source")
    return {name: digest for name, digest in files.items() if name not in TASK_REVISIONS}


def methods_inventory(files):
    files = strict_inventory(files)
    for name, digest in STRICT_BOUND.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed strict bound source")
    return {name: digest for name, digest in files.items() if name not in STRICT_BOUND}


def link_inventory(files):
    files = methods_inventory(files)
    for name, digest in BRANCH_METHODS.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed branch methods source")
    return {name: digest for name, digest in files.items() if name not in BRANCH_METHODS}


def face_inventory(files):
    files = link_inventory(files)
    for name, digest in FACE_LINK.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed face link source")
    return {name: digest for name, digest in files.items() if name not in FACE_LINK}


def trial_inventory(files):
    files = face_inventory(files)
    for name, digest in FACE_TRIAL.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed face trial source")
    return {name: digest for name, digest in files.items() if name not in FACE_TRIAL}


def agent_inventory(files):
    files = trial_inventory(files)
    for name, digest in BRANCH_TRIAL.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed branch trial source")
    previous = {name: digest for name, digest in files.items() if name not in BRANCH_TRIAL}
    for name, (old, current) in BRANCH_TRIAL_EDITS.items():
        require(previous.get(name) == current, "/source/"+name, "unreviewed branch trial change")
        previous[name] = old
    return previous


def review_inventory(files):
    files = agent_inventory(files)
    for name, digest in BRANCH_AGENT.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed branch agent source")
    return {name: digest for name, digest in files.items() if name not in BRANCH_AGENT}


def branch_inventory(files):
    files = review_inventory(files)
    for name, digest in BRANCH_REVIEW.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed branch review source")
    previous = {name: digest for name, digest in files.items() if name not in BRANCH_REVIEW}
    for name, (old, current) in BRANCH_REVIEW_EDITS.items():
        require(previous.get(name) == current, "/source/"+name, "unreviewed branch review change")
        previous[name] = old
    return previous


def symbolic_inventory(files):
    files = branch_inventory(files)
    for name, digest in BRANCH_BOUND.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed branch-bound source")
    return {name: digest for name, digest in files.items() if name not in BRANCH_BOUND}


def mps_inventory(files):
    files = symbolic_inventory(files)
    for name, digest in SYMBOLIC_MAP.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed symbolic map source")
    previous = {name: digest for name, digest in files.items() if name not in SYMBOLIC_MAP}
    for name, (old, current) in SYMBOLIC_MAP_EDITS.items():
        require(previous.get(name) == current, "/source/"+name, "unreviewed symbolic map change")
        previous[name] = old
    return previous


def replication_inventory(files):
    files = mps_inventory(files)
    for name, digest in MPS_INPUT.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed mps_input source")
    previous = {name: digest for name, digest in files.items() if name not in MPS_INPUT}
    for name, (old, current) in MPS_INPUT_EDITS.items():
        require(previous.get(name) == current, "/source/"+name, "unreviewed mps_input change")
        previous[name] = old
    return previous


def dispatch_inventory(files):
    files = replication_inventory(files)
    for name, digest in REPLICATION.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed replication source")
    previous = {name: digest for name, digest in files.items() if name not in REPLICATION}
    for name, (old, current) in REPLICATION_EDITS.items():
        require(previous.get(name) == current, "/source/"+name, "unreviewed replication change")
        previous[name] = old
    return previous


def reformulation_inventory(files):
    files = dispatch_inventory(files)
    for name, digest in DISPATCH.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed dispatch source")
    previous = {name: digest for name, digest in files.items() if name not in DISPATCH}
    for name, (old, current) in DISPATCH_EDITS.items():
        require(previous.get(name) == current, "/source/"+name, "unreviewed dispatch change")
        previous[name] = old
    return previous


def ablation_inventory(files):
    files = reformulation_inventory(files)
    for name, digest in REFORMULATION.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed reformulation source")
    previous = {name: digest for name, digest in files.items() if name not in REFORMULATION}
    for name, (old, current) in REFORMULATION_EDITS.items():
        require(previous.get(name) == current, "/source/"+name, "unreviewed reformulation change")
        previous[name] = old
    return previous


def session_inventory(files):
    files = ablation_inventory(files)
    for name, digest in ABLATION.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed ablation source")
    previous = {name: digest for name, digest in files.items() if name not in ABLATION}
    for name, (old, current) in ABLATION_EDITS.items():
        require(previous.get(name) == current, "/source/"+name, "unreviewed ablation change")
        previous[name] = old
    return previous


def gap_inventory(files):
    files = session_inventory(files)
    for name, digest in SESSION.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed session source")
    previous = {name: digest for name, digest in files.items() if name not in SESSION}
    for name, (old, current) in SESSION_EDITS.items():
        require(previous.get(name) == current, "/source/"+name, "unreviewed session change")
        previous[name] = old
    return previous


def paths_inventory(files):
    files = gap_inventory(files)
    for name, digest in RATIO_SEARCH.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed ratio search source")
    return {name: digest for name, digest in files.items() if name not in RATIO_SEARCH}


def map_inventory(files):
    files = paths_inventory(files)
    for name, digest in PATHS.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed obligation source")
    previous = {name: digest for name, digest in files.items() if name not in PATHS}
    for name, (old, current) in PARSER.items():
        require(previous.get(name) == current, "/source/"+name, "unreviewed parser change")
        previous[name] = old
    return previous


def separation_inventory(files):
    files = map_inventory(files)
    for name, digest in FIXED_MAP.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed transfer source")
    previous = {name: digest for name, digest in files.items() if name not in FIXED_MAP}
    for name, (old, current) in STUDY_REPLAY.items():
        require(previous.get(name) == current, "/source/"+name, "unreviewed study replay change")
        previous[name] = old
    return previous


def fixed_inventory(files):
    files = separation_inventory(files)
    for name, digest in SEPARATION.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed separation source")
    return {name: digest for name, digest in files.items() if name not in SEPARATION}


def _docs(name, digest):
    if name not in DEVELOPMENT:
        return digest
    old, new = DEVELOPMENT[name]
    require(digest == new, "/source/"+name, "unreviewed development change")
    return old


def docs_inventory(files):
    """Reverse only the recorded development delta, without changing live checks."""
    files = fixed_inventory(files)
    for name, digest in ADDED.items():
        require(files.get(name) == digest, "/source/"+name, "missing or changed source")
    return {name: _docs(name, digest) for name, digest in files.items() if name not in ADDED}


def _previous(name, digest):
    digest = _docs(name, digest)
    if name not in PAIRS:
        return digest
    old, new = PAIRS[name]
    require(digest == new, "/source/"+name, "unreviewed source change")
    return old


def predecessor(files):
    """Rebuild the inventory to check against the original 401-file digest."""
    previous = docs_inventory(files)
    for name, (old, new) in PAIRS.items():
        if name in previous:
            require(previous[name] == new, "/source/"+name, "unreviewed source change")
            previous[name] = old
    return previous


def check_extension(current, name, recorded, baseline, path):
    entry = current["additions"].get(name)
    if baseline == PREVIOUS and current["baseline"] == CURRENT and entry is not None:
        entry = dict(entry, digest=_previous(name, entry["digest"]))
    compare(entry, recorded, path+name)


def replay_scope(live, saved):
    """Retain the recorded identity only for an exact match to the old protocol."""
    if type(saved) is dict and saved.get("baseline") == PREVIOUS and live["baseline"] == CURRENT:
        sources = {name: _previous(name if "/" in name else "tests/p7/"+name, value)
                   for name, value in live["sources"].items()}
        live = dict(live, baseline=PREVIOUS, sources=sources)
    compare(saved, live, "/scope")
    return live
